module
public import SampleBE50

@[expose] public section

/-! Conditioning an independent word on its empirical histogram.
The test may take arbitrary nonnegative values, and only its values
on the prescribed slice need to control the event under study. -/

noncomputable section
open scoped Classical
open Finset Real
namespace PaperB.Penalty87

open HistBE50 ModeBE50 DrawO50

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    {f : I → ℕ}

/-- The mass lower bound also ensures that the slice is nonempty. -/
theorem histogram_card_pos (hf : ∑ i, f i = Fintype.card X)
    (hn : 0 < Fintype.card X) : 0 < ((slice X f).card : ℝ) := by
  have hm := (exp_pos _).trans_le (mode X hf hn)
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg _)
  rw [he, zero_mul] at hm
  exact (lt_irrefl 0) hm

/-- A nonnegative test on the uniform histogram slice is bounded by
its independent expectation times the reciprocal mass estimate. -/
theorem histogram_expect_upper (hf : ∑ i, f i = Fintype.card X)
    (hn : 0 < Fintype.card X) (F : (X → I) → ℝ) (hF : ∀ g, 0 ≤ F g) :
    (∑ g ∈ slice X f, F g) / (slice X f).card ≤
      exp (price I (Fintype.card X)) * DrawO50.E (empirical f (Fintype.card X)) F := by
  let p := empirical f (Fintype.card X)
  have hp : Law p := law hf hn
  have htransfer : likelihood p f * ∑ g ∈ slice X f, F g ≤ DrawO50.E p F := by
    rw [Finset.mul_sum, DrawO50.E]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (slice X f))
      (fun g _ _ => mul_nonneg (DrawO50.positive hp g) (hF g)))
    refine (sum_congr rfl fun g hg => ?_).le
    rw [weight, HistBE50.prod, HistBE50.mem.mp hg]
    rfl
  have hprice := mode X hf hn
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)] at hprice
  have htotal := mul_le_mul_of_nonneg_right hprice
    (sum_nonneg (s := slice X f) (fun g _ => hF g))
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htransfer (exp_pos (price I (Fintype.card X))).le)
    (histogram_card_pos hf hn).le
  rw [div_le_iff₀ (histogram_card_pos hf hn)]
  unfold p at hprod
  linarith only [htotal, hprod]

/-- Weighted event bound on the slice. It suffices to check the
threshold on tested words with the prescribed frequencies. -/
theorem histogram_event_upper (hf : ∑ i, f i = Fintype.card X)
    (hn : 0 < Fintype.card X) (F : (X → I) → ℝ) (hF : ∀ g, 0 ≤ F g)
    (P : (X → I) → Prop) {a : ℝ} (ha : 0 < a)
    (hP : ∀ g, freq g = f → P g → a ≤ F g) :
    (((slice X f).filter P).card : ℝ) / (slice X f).card ≤
      exp (price I (Fintype.card X)) * DrawO50.E (empirical f (Fintype.card X)) F / a := by
  have hsum : (((slice X f).filter P).card : ℝ) * a ≤ ∑ g ∈ slice X f, F g := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset P (slice X f))
      (fun g _ _ => hF g))
    exact sum_le_sum (fun g hg =>
      hP g (HistBE50.mem.mp (mem_filter.mp hg).1) (mem_filter.mp hg).2)
  rw [le_div_iff₀ ha, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hsum (histogram_card_pos hf hn).le).trans
    (histogram_expect_upper hf hn F hF)

/-- The same bound for a uniform bijection onto positions with given labels. -/
theorem histogram_hits_upper (h : Y → I) (e : X ≃ Y) (hn : 0 < Fintype.card X)
    (F : (X → I) → ℝ) (hF : ∀ g, 0 ≤ F g)
    (P : (X → I) → Prop) {a : ℝ} (ha : 0 < a)
    (hP : ∀ g, freq g = freq h → P g → a ≤ F g) :
    ((ProjectBE50.hits X h P).card : ℝ) / (Fintype.card X).factorial ≤
      exp (price I (Fintype.card X)) *
        DrawO50.E (empirical (freq h) (Fintype.card X)) F / a := by
  rw [ProjectBE50.fraction h P e]
  exact histogram_event_upper ((HistBE50.total h).trans (Fintype.card_congr e).symm)
    hn F hF P ha hP

end PaperB.Penalty87

#print axioms PaperB.Penalty87.histogram_card_pos
#print axioms PaperB.Penalty87.histogram_expect_upper
#print axioms PaperB.Penalty87.histogram_event_upper
#print axioms PaperB.Penalty87.histogram_hits_upper
