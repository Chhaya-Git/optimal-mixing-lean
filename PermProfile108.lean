module
public import Align107
public import Cost107

@[expose] public section

/-! Column relabelling transports both endpoints of an edge and every
letter of a word. The new indices are mapped back to the old indices,
as in permuteCols. No condition at zero-mass source cells is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

def permCell (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Cell q) :=
  Equiv.prodCongr (Equiv.refl _) σ

def permWord (d : ℕ) (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin d → Cell q) where
  toFun z i := permCell σ (z i)
  invFun z i := (permCell σ).symm (z i)
  left_inv z := funext fun i => (permCell σ).symm_apply_apply (z i)
  right_inv z := funext fun i => (permCell σ).apply_symm_apply (z i)

def permuteProfile (P : Cell q → (Fin d → Cell q) → ℝ) (σ : Equiv.Perm (Fin q))
    (a : Cell q) (z : Fin d → Cell q) := P (permCell σ a) (permWord d σ z)

theorem cell_permute (x : Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) (a : Cell q) :
    cell (permuteCols x σ) a = cell x (permCell σ a) := rfl

theorem valid_permute (σ : Equiv.Perm (Fin q)) (a : Cell q) (z : Fin d → Cell q) :
    valid (permCell σ a) (permWord d σ z) ↔ valid a z := by
  constructor
  · rintro ⟨hc,h₁,h₂⟩
    refine ⟨fun i => ⟨(hc i).1,fun hi => (hc i).2 (congrArg σ hi)⟩,h₁,?_⟩
    intro k hk
    obtain ⟨i,hi⟩ := h₂ (σ k) (fun he => hk (σ.injective he))
    exact ⟨i,σ.injective hi⟩
  · rintro ⟨hc,h₁,h₂⟩
    refine ⟨fun i => ⟨(hc i).1,fun hi => (hc i).2 (σ.injective hi)⟩,h₁,?_⟩
    intro k hk
    obtain ⟨i,hi⟩ := h₂ (σ.symm k) (fun he => hk ((σ.apply_symm_apply k).symm.trans
      (congrArg σ he)))
    exact ⟨i,(congrArg σ hi).trans (σ.apply_symm_apply k)⟩

theorem freq_permute (P : Cell q → (Fin d → Cell q) → ℝ) (σ : Equiv.Perm (Fin q))
    (a b : Cell q) :
    freq (permuteProfile P σ a) b = freq (P (permCell σ a)) (permCell σ b) := by
  unfold freq
  refine congrArg (fun r : ℝ => r/d) ?_
  refine Fintype.sum_equiv (permWord d σ) _ _ (fun z => ?_)
  refine sum_congr rfl fun i _ => ?_
  have he : permWord d σ z i = permCell σ b ↔ z i = b :=
    (permCell σ).injective.eq_iff
  by_cases h : z i = b <;> simp only [he,permuteProfile,h,ite_true,ite_false]

theorem edgeLaw_permute (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    edgeLaw (permuteCols x σ) (permuteProfile P σ) =
      edgeLaw x P ∘ Equiv.prodCongr (permCell σ) (permCell σ) := by
  funext e
  rw [edgeLaw,cell_permute,freq_permute]
  rfl

theorem Profile.permute (H : Profile x P) (σ : Equiv.Perm (Fin q)) :
    Profile (permuteCols x σ) (permuteProfile P σ) where
  bal := balanced_permute H.bal σ
  len := H.len
  law a ha := by
    have hp := H.law (permCell σ a) ha
    exact ⟨fun z => hp.nn (permWord d σ z),
      (Equiv.sum_comp (permWord d σ) (P (permCell σ a))).trans hp.total⟩
  support a ha z hz := (valid_permute σ a z).mp
    (H.support (permCell σ a) ha (permWord d σ z) hz)
  reversal a b := by
    rw [cell_permute,cell_permute,freq_permute,freq_permute]
    exact H.reversal _ _

private theorem entropy_comp_perm {A : Type*} [Fintype A] (f : A → ℝ)
    (e : Equiv.Perm A) : entropy (f ∘ e) = entropy f :=
  congrArg Neg.neg (Equiv.sum_comp e (fun i => f i * log (f i)))

theorem phi_permute (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    phi (permuteCols x σ) (permuteProfile P σ) = phi x P := by
  have hc : entropy (cell (permuteCols x σ)) = entropy (cell x) :=
    entropy_comp_perm (cell x) (permCell σ)
  have hw (a : Cell q) :
      entropy (permuteProfile P σ a) = entropy (P (permCell σ a)) :=
    entropy_comp_perm (P (permCell σ a)) (permWord d σ)
  have hm : ∑ a, cell (permuteCols x σ) a * entropy (permuteProfile P σ a) =
      ∑ a, cell x a * entropy (P a) := by
    simp_rw [cell_permute,hw]
    exact Equiv.sum_comp (permCell σ) (fun a => cell x a * entropy (P a))
  rw [phi,phi,hc,hm,edgeLaw_permute,entropy_comp_perm]

theorem Profile.align (H : Profile x P) :
    ∃ (σ : Equiv.Perm (Fin q)) (P' : Cell q → (Fin d → Cell q) → ℝ),
      Profile (permuteCols x σ) P' ∧ Aligned (permuteCols x σ) ∧
      phi (permuteCols x σ) P' = phi x P := by
  obtain ⟨σ,_,ha,_⟩ := PaperB.Overlap107.align H.bal
  exact ⟨σ,permuteProfile P σ,H.permute σ,ha,phi_permute x P σ⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.freq_permute
#print axioms PaperB.Overlap107.Profile.permute
#print axioms PaperB.Overlap107.phi_permute
#print axioms PaperB.Overlap107.Profile.align
