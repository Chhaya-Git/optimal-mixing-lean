module
public import TiltX50

@[expose] public section

/-! The exponential moment gives an upper cut estimate with room for the uniform union bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace TailX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open StepX50 ExpandX50 TiltX50

def level (A B : Finset V) (d : ℕ) (ℓ : ℝ) :=
  5/4*((d:ℝ)/Fintype.card V)*A.card*B.card + 1024*ℓ*(A.card+(B.card:ℝ))
def high (A B : Finset V) (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  level A B d ℓ < edges G A B

lemma estimate (H : Data (Fintype.card V) d ℓ)
    (ha : 64*(A.card+B.card) ≤ Fintype.card V) :
    uniform d (high A B d ℓ) * exp (level A B d ℓ/32) ≤
      exp (density (Fintype.card V) d * ((A.card:ℝ)*B.card/30)) := by
  have h := Nat.mul_le_mul_left 64 (card_union_le A B)
  have he := transform H (h.trans ha) (nonnegative A B)
  refine le_trans ?_ (he.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (TiltX50.sum A B) (by unfold density; positivity))))
  rw [uniform,div_mul_eq_mul_div,← nsmul_eq_mul,← sum_const]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun g _ _ => by rw [moment]; exact (exp_pos _).le))
  intro G hg
  rw [moment]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (mem_filter.mp hg).2.le (by norm_num))

theorem tail (H : Data (Fintype.card V) d ℓ)
    (ha : 64*(A.card+B.card) ≤ Fintype.card V) :
    uniform d (high A B d ℓ) ≤ exp (-32*ℓ*(A.card+(B.card:ℝ))) := by
  apply le_of_mul_le_mul_right _ (exp_pos (level A B d ℓ/32))
  refine (estimate H ha).trans ?_
  rw [← exp_add,exp_le_exp,density,level]
  have hn := H.hn
  field_simp
  linarith only [show 0 ≤ (d:ℝ)*A.card*B.card by positivity]

end TailX50
#print axioms TailX50.tail
