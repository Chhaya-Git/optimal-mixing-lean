module
public import Overlap107

@[expose] public section

/-! Entropy and change of measure on a finite support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {A : Type*} [Fintype A] {d : ℕ}

structure Law (p : A → ℝ) : Prop where
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

def entropy (p : A → ℝ) := -∑ a, p a * log (p a)

variable {p r : A → ℝ}

theorem Law.some_pos (hp : Law p) : ∃ a, 0 < p a := by
  by_contra! h
  have he := sum_nonpos (s:=univ) fun a _ => h a
  linarith only [hp.total,he]

theorem positive_sum (hp : Law p) (hr : ∀ a, 0 ≤ r a)
    (hs : ∀ a, 0 < p a → 0 < r a) : 0 < ∑ a, r a := by
  obtain ⟨a,h⟩ := hp.some_pos
  exact (hs a h).trans_le (single_le_sum (fun b _ => hr b) (mem_univ a))

theorem gibbs (hp : Law p) (hr : ∀ a, 0 ≤ r a)
    (hs : ∀ a, 0 < p a → 0 < r a) :
    entropy p + (∑ a, p a * log (r a)) ≤ log (∑ a, r a) := by
  let m := ∑ a, r a
  have hm : 0 < m := positive_sum hp hr hs
  have h (a : A) : p a * log (r a) - p a * log (p a) - log m * p a ≤ r a/m - p a := by
    rcases (hp.nn a).eq_or_lt with h|h
    · rw [← h]; simpa using div_nonneg (hr a) hm.le
    have ha := hs a h
    have hb := log_le_sub_one_of_pos (div_pos (div_pos ha hm) h)
    rw [log_div (div_pos ha hm).ne' h.ne', log_div ha.ne' hm.ne'] at hb
    have ht := mul_le_mul_of_nonneg_right hb h.le
    simp only [sub_mul,div_mul_cancel₀ _ h.ne'] at ht
    linarith only [ht]
  have hu := sum_le_sum (s:=univ) (fun a _ => h a)
  simp only [sum_sub_distrib,←mul_sum,←sum_div,hp.total] at hu
  have he : (∑ a, r a)/m = 1 := div_self hm.ne'
  rw [he] at hu
  unfold entropy
  change _ ≤ log m
  linarith only [hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.positive_sum
#print axioms PaperB.Overlap107.gibbs
