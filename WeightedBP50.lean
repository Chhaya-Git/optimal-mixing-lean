module
public import CodeBP50

@[expose] public section

/-! A simultaneous Bernstein comparison at every integer tilt scale. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB TiltBO50 ScalarBO50 TailBO50 EnsembleY50 RangeF50
namespace WeightedBP50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k s q : ℕ} {ℓ r x y u B z : ℝ}

open CodeBP50

def failure (d k : ℕ) (ℓ : ℝ) (w : V → Letter k) (G : Network V) :=
  SparseM50.small 4 (1/(d:ℝ)^3) G ∧
  excess (left ∘ w) (right ∘ w) ℓ (d/(Fintype.card V:ℝ)) k
    (WordsBP50.support (noneAt k) w).card G

def error (n d : ℕ) (ℓ : ℝ) :=
  2*(d:ℝ)^3/n + exp (-(PayBP50.floor n d * ℓ))

variable (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m)
include H h

lemma single (hk : 1 ≤ k) (hu : k ≤ d) (w : V → Letter k) :
    uniform d (failure d k ℓ w) ≤
      exp (-10*(PayBP50.floor (Fintype.card V) d*ℓ) -
        8*ℓ*(WordsBP50.support (noneAt k) w).card) := by
  let S := WordsBP50.support (noneAt k) w
  have he : Fintype.card (Letter k) ≤ 9*d := CodeBP50.size hu (Nat.cast_pos.mp H.data.hd)
  by_cases hs : (S.card:ℝ) ≤ PayBP50.floor (Fintype.card V) d
  · have ht (G : Network V) : ¬failure d k ℓ w G :=
      fun hh => SmallBP50.tiny H (f:=left ∘ w) (g:=right ∘ w) (Nat.cast_nonneg _) (fun i => CodeBP50.unit (w i)) (fun i => CodeBP50.limit (w i))
        (outside w) hh.1 hs hh.2
    simp [uniform,ht,(exp_pos _).le]
  refine (LawM50.mono d (fun _ _ h => h.2)).trans ?_
  refine (TailBO50.bound left right w S.card (Nat.cast_pos.mpr hk) H.data h
    CodeBP50.unit CodeBP50.limit).trans ?_
  exact exp_le_exp.mpr (PayBP50.payment H h he (le_of_not_ge hs))

lemma fixed (hk : 1 ≤ k) (hu : k ≤ d) :
    uniform d (fun G : Network V => SparseM50.small 4 (1/(d:ℝ)^3) G ∧ ¬test d k ℓ G) ≤
      exp (-4*(PayBP50.floor (Fintype.card V) d*ℓ)) := by
  refine (WordsBP50.union d (noneAt k) (8*ℓ) (failure d k ℓ) ?_ (single H h hk hu)).trans ?_
  · intro G hg
    obtain ⟨hw,hf⟩ := hg
    unfold test at hf
    push Not at hf
    exact ⟨hf.choose,hw,hf.choose_spec⟩
  apply exp_le_exp.mpr
  have hs := PayBP50.support H (CodeBP50.size hu (Nat.cast_pos.mp H.data.hd))
  have hp := PayBP50.unit H
  linarith only [hs,hp,mul_le_mul_of_nonneg_left H.data.hl
    (by linarith : 0 ≤ PayBP50.floor (Fintype.card V) d)]

theorem probability :
    uniform d (fun G : Network V => ¬event d ℓ G) ≤ error (Fintype.card V) d ℓ := by
  let Q := fun G : Network V => SparseM50.small 4 (1/(d:ℝ)^3) G ∧ ¬event d ℓ G
  refine (UnionH50.two d (B:=Q) ?_).trans (add_le_add (AppliedM50.two H.data) ?_)
  · exact fun _ h => or_iff_not_imp_left.mpr fun t => ⟨not_not.mp t,h⟩
  let E := Finset.Icc 1 d
  let P := fun k (G : Network V) => SparseM50.small 4 (1/(d:ℝ)^3) G ∧ ¬test d k ℓ G
  refine (UnionH50.union d E P ?_).trans ?_
  · rintro G ⟨hs,hf⟩
    unfold event at hf
    push Not at hf
    obtain ⟨k,hk,hu,he⟩ := hf
    exact ⟨k,mem_Icc.mpr ⟨hk,hu⟩,hs,he⟩
  refine (sum_le_sum fun k hk => fixed H h (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).trans ?_
  rw [sum_const,nsmul_eq_mul,show E.card=d by simp [E]]
  conv => lhs; lhs; rw [← H.data.log]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [H.data.hℓ,
    mul_le_mul_of_nonneg_right (PayBP50.unit H) H.data.hℓ.le])

end WeightedBP50
#print axioms WeightedBP50.probability
