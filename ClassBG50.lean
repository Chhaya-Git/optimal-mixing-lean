module
public import PenaltyBG50

@[expose] public section

/-! The size of a histogram class is at most the exponential of n times its entropy. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace ClassBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open PenaltyBG50

lemma price_bound (X : Type*) [Fintype X] (S : Finset (X → I)) :
    ((S.image freq).card:ℝ) ≤ exp (price I (Fintype.card X)) := by
  let label : (X → I) → I → Fin (Fintype.card X+1) :=
    fun g i => ⟨freq g i, Nat.lt_succ_of_le (card_le_univ _)⟩
  have hs : S.image freq ⊆
      univ.image (fun x : I → Fin (Fintype.card X+1) => fun i => (x i).val) := by
    intro f hf
    obtain ⟨g,_,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨label g,mem_univ _,rfl⟩
  have he := (card_le_card hs).trans card_image_le
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at he
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,price,exp_nat_mul,exp_add,exp_log (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [add_one_le_exp 1,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]

lemma term (f n : ℕ) (hn : 0 < n) :
    ((f:ℝ)/n)^f = exp ((n:ℝ)*((f:ℝ)/n*log (f/n))) := by
  have he : (n:ℝ)*((f:ℝ)/n*log (f/n)) = (f:ℝ)*log (f/n) := by field_simp
  rw [he,exp_nat_mul]
  by_cases h : f = 0
  · simp [h]
  rw [exp_log (by positivity)]

lemma count (X : Type*) [Fintype X] (f : I × I → ℕ)
    (hn : 0 < Fintype.card X) (hf : ∑ i, f i = Fintype.card X) :
    ((slice X f).card:ℝ) ≤ exp ((Fintype.card X:ℝ)*entropy
      (empirical f (Fintype.card X))) := by
  have h := SampleBE50.mass X (ModeBE50.law hf hn) f
  simp only [likelihood,empirical,term _ _ hn,← Real.exp_sum,← mul_sum] at h
  unfold entropy empirical
  rw [mul_neg,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact h

end ClassBG50
#print axioms ClassBG50.count
