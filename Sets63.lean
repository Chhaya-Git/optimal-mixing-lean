module
public import Relative63

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

/-- Directed incidence with multiplicity on the overlap. -/
def count (G : Network V) (A B : Finset V) :=
  ∑ x ∈ A, ((G.nb x ∩ B).card : ℝ)

omit [Fintype V] in
lemma eval_count (G : Network V) (A B : Finset V) :
    count G A B = ∑ x ∈ A, ∑ y ∈ B, if y ∈ G.nb x then (1 : ℝ) else 0 := by
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_filter,show B.filter (· ∈ G.nb x) = G.nb x ∩ B by ext; simp [and_comm]]
  simp

omit [Fintype V] in
lemma symmetry (G : Network V) (A B : Finset V) : count G A B = count G B A := by
  rw [eval_count, eval_count, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.sym y x]

lemma cut_bound (c : Cuts G r R) (A B : Finset V) :
    count G A B ≤ 5/4 * A.card * (r * B.card) + R * (A.card+B.card) := by
  let y := fun x => if x ∈ B then (1:ℝ) else 0
  have h (S : Finset V) : ∑ x ∈ S, y x = ((S ∩ B).card:ℝ) := by
    unfold y
    rw [←sum_filter,show S.filter (· ∈ B) = S ∩ B by ext; simp]
    simp
  have a := (abs_le.mp (c A y (by intro x; unfold y; split <;> simp)
    (by intro x; unfold y; split <;> simp))).2
  simp only [h,univ_inter] at a
  unfold count
  linarith only [a]

lemma narrow_count (c : Cuts G r R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hX : (X.card : ℝ) ≤ 2 * P) (A : Finset V) :
    count G A (A ∩ X) ≤ (3*r*P+2*R)*A.card := by
  have a : ((A ∩ X).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card inter_subset_right
  have b : ((A ∩ X).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card inter_subset_left
  have g := mul_le_mul_of_nonneg_left (a.trans hX)
    (show 0 ≤ r*(A.card:ℝ) by positivity)
  have e := mul_le_mul_of_nonneg_left hX hr
  linarith only [cut_bound c A (A ∩ X),g,mul_le_mul_of_nonneg_left b hR,
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) A.card),
    show 0 ≤ r * (X.card:ℝ) * (A.card:ℝ) by positivity]

end Rows63
