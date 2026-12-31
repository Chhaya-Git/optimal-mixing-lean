module
public import ApplyB50

@[expose] public section

/-! Exclude triangles and the closed neighbourhood of the pins and
the mark. The rest have full permanent lists and independent neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace RegularB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open BulkB50 CoverB50

def shadow (A : Network V) (D : Finset V) := D ∪ D.biUnion A.nb

def triangle (A : Network V) (v : V) := ¬Indep A (A.nb v)

structure geometry (A : Network V) (ℓ : ℝ) (p : ℕ) : Prop where
  large : 10^36 ≤ ℓ
  deg : ∀ v, ((A.nb v).card:ℝ) ≤ exp ℓ
  active : ∀ v, (A.nb v).Nonempty
  triangle_bound : mass (triangle A) ≤ (Fintype.card V:ℝ)/2048
  pins : ℓ * (1+exp ℓ) * (p+1) ≤ Fintype.card V

omit [Fintype V] in
lemma outside {v : V} {U : Finset V} (h : v ∉ shadow A U) :
    v ∉ U ∧ ∀ y ∈ A.nb v, y ∉ U := by
  refine ⟨fun e => h (mem_union_left _ e),fun y hy e => ?_⟩
  exact h (mem_union_right _ (mem_biUnion.mpr ⟨y,e,(A.sym _ _).mp hy⟩))

variable {p : ℕ} (D : geometry A ℓ p)
include D

lemma size (U : Finset V) (h : U.card ≤ p) (x : V) :
    ((shadow A (insert x U)).card:ℝ) ≤ (Fintype.card V:ℝ)/ℓ := by
  let S := insert x U
  have h1 : (S.card:ℝ) ≤ (p:ℝ)+1 := by
    exact_mod_cast (card_insert_le x U).trans (Nat.add_le_add_right h 1)
  have h2 : ((S.biUnion A.nb).card:ℝ) ≤ ∑ v ∈ S, ((A.nb v).card:ℝ) :=
    by exact_mod_cast card_biUnion_le
  have h3 := h2.trans (sum_le_sum (s:=S) fun v _ => D.deg v)
  rw [sum_const,nsmul_eq_mul] at h3
  have hp : 0 < ℓ := by linarith [D.large]
  have h4 : ((shadow A S).card:ℝ) ≤ (S.card:ℝ) + ((S.biUnion A.nb).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  refine le_trans (b:=(1+exp ℓ)*((p:ℝ)+1)) ?_ ?_
  · change ((shadow A S).card:ℝ) ≤ _
    linarith only [h4,h3,h1,mul_le_mul_of_nonneg_left h1 (exp_pos ℓ).le]
  rw [le_div_iff₀ hp]
  linarith only [D.pins]

theorem regularity (U : Finset V) (h : U.card ≤ p) (x : V) (L : V → Finset C)
    (hl : ∀ v, v ∉ shadow A (insert x U) → L v = univ) :
    regular (Free45.cut A U) L ℓ x := by
  let Y := shadow A (insert x U)
  let G := Free45.cut A U
  have eq (v : V) (hy : v ∉ Y) : G.nb v = A.nb v := by
    obtain ⟨h1,h2⟩ := outside hy
    ext y
    rw [show G = _ from rfl,Free45.mem_cut]
    exact ⟨fun h => h.2.2,fun he => ⟨fun e => h1 (mem_insert_of_mem e),
      fun e => h2 y he (mem_insert_of_mem e),he⟩⟩
  have hs := size D U h x
  have h1 : mass (isolated G) ≤ (Y.card:ℝ) := by
    rw [mass_eq_card]
    refine Nat.cast_le.mpr (card_le_card fun v hv => by_contra fun hy => ?_)
    exact (mem_filter.mp hv).2 (by rw [eq v hy]; exact D.active v)
  refine ⟨h1.trans hs,?_⟩
  have h2 (v : V) : ind (¬eligible G L x v) ≤ ind (v ∈ Y) + ind (triangle A v) := by
    have hu : ind (¬eligible G L x v) ≤ 1 := (Copy50.indicator _ _).2
    by_cases hy : v ∈ Y
    · rw [ind_pos hy]
      exact hu.trans (le_add_of_nonneg_right (ind_nonneg _))
    by_cases ht : triangle A v
    · rw [ind_pos ht]
      exact hu.trans (le_add_of_nonneg_left (ind_nonneg _))
    obtain ⟨hv,he⟩ := outside hy
    have hg : eligible G L x v := by
      rw [eligible,eq v hy]
      refine ⟨fun e => hv (mem_insert.mpr (Or.inl e)),
        fun e => he x e (mem_insert_self _ _),D.active v,?_,hl v hy⟩
      exact fun y hy z hz => (of_not_not ht : Indep A (A.nb v)) y hy z
        ((Free45.mem_cut A).mp hz).2.2
    rw [ind_neg (not_not.mpr hg)]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  have hh := sum_le_sum (s:=univ) fun v _ => h2 v
  rw [sum_add_distrib,show (∑ v, ind (v ∈ Y)) = (Y.card:ℝ) by
    simpa [mass] using mass_eq_card (fun v => v ∈ Y)] at hh
  have hp : 0 < ℓ := by linarith [D.large]
  have he : (Fintype.card V:ℝ)/ℓ ≤ (Fintype.card V:ℝ)/2048 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith [D.large])
  refine hh.trans ((add_le_add (hs.trans he) D.triangle_bound).trans ?_)
  linarith

end RegularB50
#print axioms RegularB50.regularity
