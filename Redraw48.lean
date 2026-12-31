module
public import Overlap44
public import Rare44

@[expose] public section

/-! Test a local event against an arbitrary square. The start is uniform on Ω,
and the terminal state is drawn from the indicated experiment. All sums over
starting states omit the common normalising factor. The rows may have zeros. -/

noncomputable section
open scoped Classical
open Finset Real Flags Rare44
namespace Redraw48
variable {Ω : Type*} [Fintype Ω]

def normSq (F : Ω → ℝ) : ℝ := ∑ s, F s ^ 2
def part (F : Ω → ℝ) (J : Ω → Prop) : ℝ := ∑ s, F s ^ 2 * ind (J s)
def condEnt (X : Experiment Ω) (F : Ω → ℝ) : ℝ :=
  ∑ s, ent (X.P s) (fun t => F t ^ 2)
def condVar (X : Experiment Ω) (F : Ω → ℝ) : ℝ :=
  ∑ s, ∑ t, X.P s t * (F t - tot (X.P s) F) ^ 2

lemma normSq_nn (F : Ω → ℝ) : 0 ≤ normSq F := sum_nonneg (fun _ _ => sq_nonneg _)

lemma row_bound {p f : Ω → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) (J : Ω → Prop) (a : ℝ)
    (hit : ∑ i, p i * ind (J i) ≤ exp (-(2*a))) :
    a * ∑ i, p i * (f i * ind (J i)) ≤ ent p f + exp (-a) * tot p f := by
  have ht : 0 ≤ tot p f := sum_nonneg fun i _ => mul_nonneg (hn i) (hf i)
  rcases ht.eq_or_lt with he | ht
  · have hz : ∀ i, p i * f i = 0 :=
      fun i => le_antisymm ((single_le_sum (f := fun j => p j * f j)
        (fun j _ => mul_nonneg (hn j) (hf j)) (mem_univ i)).trans_eq he.symm)
        (mul_nonneg (hn i) (hf i))
    rw [PaperB.Overlap.zero_mean hn hf he.symm, ← he]
    simp only [← mul_assoc, hz, zero_mul, sum_const_zero, mul_zero, add_zero, le_refl]
  have cost (i : Ω) :
      a * (f i * ind (J i)) ≤ PaperB.Overlap.cost (tot p f) (f i) +
      tot p f * exp a * ind (J i) := by
    by_cases h : J i
    · rw [ind_pos h, mul_one, mul_one]
      have h₀ := PaperB.Overlap.cost_nn (mul_pos ht (exp_pos a)) (hf i)
      unfold PaperB.Overlap.cost at *
      rw [log_mul ht.ne' (exp_pos _).ne', log_exp] at h₀
      linarith
    · rw [ind_neg h, mul_zero, mul_zero, mul_zero, add_zero]
      exact PaperB.Overlap.cost_nn ht (hf i)
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cost i) (hn i)
  simp only [mul_add, sum_add_distrib, PaperB.Overlap.at_mean p f hp] at h
  simp_rw [mul_left_comm (p _) a, ← mul_sum, mul_left_comm (p _) (tot p f * exp a), ← mul_sum] at h
  refine h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hit
    (mul_nonneg ht.le (exp_pos a).le)).trans_eq ?_))
  rw [mul_assoc, ← exp_add, show a + -(2*a) = -a by ring, mul_comm]

/-- Conditional entropy bound for a redraw hitting J with chance at most exp(-2a). -/
theorem entropy_bound (F : Ω → ℝ) (X : Experiment Ω) (J : Ω → Prop)
    {a : ℝ} (ha : 0 < a) (hp : ∀ s, X.hit J s ≤ exp (-(2*a))) :
    part F J ≤ exp (-a) / a * normSq F + condEnt X F / a := by
  have h := sum_le_sum (s := univ) fun s _ => row_bound (X.stochastic s) (X.nonneg s)
    (f := fun t => F t ^ 2) (fun _ => sq_nonneg _) J a (hp s)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  have hp' : part F J = ∑ s, ∑ t, X.P s t * (F t ^ 2 * ind (J t)) :=
    X.sum_eq (fun t => F t ^ 2 * ind (J t))
  have hn : normSq F = ∑ s, tot (X.P s) (fun t => F t ^ 2) := X.sum_eq (fun t => F t ^ 2)
  change a * _ ≤ condEnt X F + exp (-a) * ∑ s, tot (X.P s) (fun t => F t ^ 2) at h
  rw [← hp', ← hn] at h
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ ha]
  linarith

/-- The last prediction uses a variance estimate, with no entropy loss. -/
theorem variance_bound (F : Ω → ℝ) (X : Experiment Ω) (J : Ω → Prop)
    {p : ℝ} (h0 : 0 ≤ p) (hp : ∀ s, X.hit J s ≤ p) :
    part F J ≤ 2*p * normSq F + 2 * condVar X F := by
  unfold part normSq condVar
  rw [X.sum_eq (fun t => F t ^ 2 * ind (J t)), X.sum_eq (fun t => F t ^ 2)]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  let b := tot (X.P s) F
  have hmean : b^2 ≤ ∑ t, X.P s t * F t ^ 2 := by
    have h : 0 ≤ ∑ t, X.P s t * (F t - b)^2 :=
      sum_nonneg fun t _ => mul_nonneg (X.nonneg s t) (sq_nonneg _)
    simp_rw [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← mul_assoc, mul_right_comm (X.P s _) 2, ← sum_mul, X.stochastic] at h
    have hb : ∑ t, X.P s t * F t = b := rfl
    rw [hb] at h
    linarith
  have h1 : ∀ t, F t^2 * ind (J t) ≤ 2 * b^2 * ind (J t) + 2 * (F t - b)^2 := by
    intro t
    by_cases h : J t
    · rw [ind_pos h, mul_one, mul_one]
      nlinarith [sq_nonneg (F t - 2*b)]
    · rw [ind_neg h, mul_zero, mul_zero]; positivity
  have h := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (h1 t) (X.nonneg s t)
  simp_rw [mul_add, mul_left_comm (X.P s _) (2*b^2), mul_left_comm (X.P s _) 2,
    sum_add_distrib, ← mul_sum] at h
  refine h.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (hp s) (by positivity : 0 ≤ 2 * b^2)).trans
    ((show 2 * b^2 * p = 2*p * b^2 by ring).trans_le
      (mul_le_mul_of_nonneg_left hmean (by positivity)))

end Redraw48
#print axioms Redraw48.entropy_bound
#print axioms Redraw48.variance_bound
