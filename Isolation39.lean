module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The deterministic type penalty and final probability transfers of Section 24. -/
open Finset Real Filter
open scoped Classical Topology
namespace PaperB.Isolation

variable {I : Type*} [Fintype I]

/-- Collision probability exceeds that of the uniform law. -/
lemma collision (x : I → ℝ) {a : ℝ} (ha : (Fintype.card I : ℝ) * a = 1)
    (hs : ∑ i, x i = 1) : a ≤ ∑ i, x i ^ 2 := by
  have h : 0 ≤ ∑ i, (x i - a)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, hs] at h
  nlinarith [congrArg (fun z : ℝ ↦ z * a) ha]

/-- A direct tangent bound proves the whole imbalance penalty at once.
The upper bounds on x avoid assigning logarithmic mass to a zero ratio. -/
theorem profile (x : I → ℝ) {a : ℝ} (ha : (Fintype.card I : ℝ) * a = 1)
    (ha' : a < 1) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i < 1) :
    (∑ i, x i * log ((1 - x i) / (1 - a))) ≤ 0 := by
  have h := sub_pos.mpr ha'
  apply nonpos_of_mul_nonpos_left _ h
  rw [sum_mul]
  calc
    _ ≤ ∑ i, (x i * a - x i ^ 2) := by
      apply sum_le_sum
      intro i _
      have ht := log_le_sub_one_of_pos (div_pos (sub_pos.mpr (hu i)) h)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (hx i)) h.le) ?_
      apply le_of_eq
      field_simp
      ring
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← sum_mul, hs, one_mul]
      exact sub_nonpos.mpr (collision x ha hs)

/-- For k hits of a pair, the obstruction to seeing both is minimised
by splitting their common mass equally. This is the two-coordinate step. -/
theorem split (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    2 * ((u + v) / 2)^k ≤ u^k + v^k := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    have h : 0 ≤ (u - v) * (u^k - v^k) := by
      rcases le_total u v with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hu h k))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hv h k))
    rw [pow_succ, pow_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih (add_nonneg hu hv)]

/-- The paired experiment. S is the event of simplicity, Y the unrestricted
count and Z a restricted count. Only nonnegative masses are needed. -/
structure Trial (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  S : Finset Ω
  Y : Ω → ℝ
  Z : Ω → ℝ
  hw : ∀ i, 0 ≤ w i
  hz : ∀ i, 0 ≤ Z i
  sub : ∀ i, Z i ≤ Y i

namespace Trial
noncomputable section
variable {Ω : Type*} [Fintype Ω] (X : Trial Ω)

def mass : ℝ := ∑ i ∈ X.S, X.w i

def mean (f : Ω → ℝ) : ℝ := ∑ i, X.w i * f i

def small (η : ℝ) : ℝ :=
  ∑ i ∈ X.S, if X.Z i ≤ η * X.mean X.Z then X.w i else 0

def failure (n s ε : ℝ) : ℝ :=
  ∑ i ∈ X.S, if X.Y i < exp (n * (s - ε)) ∨ exp (n * (s + ε)) < X.Y i
    then X.w i else 0

/-- Upper tail by the first moment in the *whole* pairing space. -/
theorem markov (a : ℝ) :
    (∑ i ∈ X.S, if exp a < X.Y i then X.w i else 0) ≤ exp (-a) * X.mean X.Y := by
  have hn i := mul_nonneg (X.hw i) (le_trans (X.hz i) (X.sub i))
  unfold mean
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X.S) (fun i _ _ ↦ hn i))
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le (X.hw i)
  · rw [zero_mul]
    exact hn i

/-- A finite two-tail estimate. The lower-tail input is a joint event,
so there is no unconditional positivity assumption on the limit. -/
theorem tails {n s ε η : ℝ} (ht : exp (-(n * ε / 2)) ≤ η)
    (hy : X.mean X.Y ≤ exp (n * (s + ε/2)))
    (hz : exp (n * (s - ε/2)) ≤ X.mean X.Z) :
    X.failure n s ε ≤ X.small η + exp (-(n * ε / 2)) := by
  have hlow : exp (n * (s - ε)) ≤ η * X.mean X.Z := by
    rw [show n * (s - ε) = -(n * ε / 2) + n * (s - ε/2) by ring, exp_add]
    exact mul_le_mul ht hz (exp_pos _).le ((exp_pos _).le.trans ht)
  have high := (X.markov (n * (s + ε))).trans (mul_le_mul_of_nonneg_left hy (exp_pos _).le)
  rw [← exp_add, show -(n * (s + ε)) + n * (s + ε/2) = -(n * ε / 2) by ring] at high
  refine le_trans ?_ (add_le_add (le_refl (X.small η)) high)
  unfold failure small
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hw := X.hw i
  have hsub := X.sub i
  split_ifs with hf hl hu hu hl hu hu <;> first | linarith | rcases hf with hf | hf <;> linarith

end
end Trial

variable {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  (X : ∀ i, Trial (Ω i)) {l : Filter ι} {n : ι → ℝ} {s c : ℝ}

/-- The index may run through any admissible degree-parity subsequence.
The positive constant c in this argument must be fixed along it. -/
theorem log_rate (hn : Tendsto n l atTop) (hc : 0 < c)
    (simplicity : ∀ᶠ i in l, c ≤ (X i).mass)
    (upper : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      (X i).mean (X i).Y ≤ exp (n i * (s + t)))
    (lower : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      exp (n i * (s - t)) ≤ (X i).mean (X i).Z)
    (smallBall : ∀ b : ℝ, 0 < b → ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in l, (X i).small η ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i ↦ (X i).failure (n i) s ε / (X i).mass) l (𝓝 0) := by
  have he := half_pos hε
  have decay : Tendsto (fun i ↦ exp (-(n i * ε / 2))) l (𝓝 0) := by
    simp only [mul_div_assoc]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const he))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [simplicity] with i hi
    refine ha.trans_le (div_nonneg ?_ (hc.le.trans hi))
    unfold Trial.failure
    exact sum_nonneg fun j _ ↦ by split <;> simp [(X i).hw j]
  intro b hb
  have hb' := half_pos (mul_pos hb hc)
  obtain ⟨η,hη,hsm⟩ := smallBall _ hb'
  filter_upwards [simplicity, upper _ he, lower _ he, hsm,
    decay.eventually_lt_const hη, decay.eventually_lt_const hb'] with i hi hy hz hs ht ht'
  apply (div_lt_iff₀ (hc.trans_le hi)).mpr
  exact lt_of_le_of_lt ((X i).tails ht.le hy hz) (by
    linarith [mul_le_mul_of_nonneg_left hi hb.le])

/-- At strictly negative upper rate, even a single isolated colouring
has vanishing probability on simple pairings. No lower moment is used. -/
theorem absence (hn : Tendsto n l atTop) (hc : 0 < c)
    (simplicity : ∀ᶠ i in l, c ≤ (X i).mass) (hs : s < 0)
    (upper : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      (X i).mean (X i).Y ≤ exp (n i * (s + t))) :
    Tendsto (fun i ↦ (∑ j ∈ (X i).S, if 1 ≤ (X i).Y j then (X i).w j else 0) /
      (X i).mass) l (𝓝 0) := by
  have he : 0 < -(s/2) := by linarith
  have decay : Tendsto (fun i ↦ exp (n i * (s + -(s/2)))) l (𝓝 0) := by
    have heq : ∀ a, a * (s + -(s/2)) = -(a * -(s/2)) := fun a ↦ by ring
    simp only [heq]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const he))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [simplicity] with i hi
    refine ha.trans_le (div_nonneg ?_ (hc.le.trans hi))
    exact sum_nonneg fun j _ ↦ by split <;> simp [(X i).hw j]
  intro b hb
  filter_upwards [simplicity, upper _ he, decay.eventually_lt_const (mul_pos hb hc)] with i hi hy ht
  apply (div_lt_iff₀ (hc.trans_le hi)).mpr
  apply lt_of_le_of_lt _ (ht.trans_le (mul_le_mul_of_nonneg_left hi hb.le))
  apply le_trans _ hy
  have h j := mul_nonneg ((X i).hw j) (((X i).hz j).trans ((X i).sub j))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (X i).S) (fun j _ _ ↦ h j))
  apply sum_le_sum
  intro j _
  split_ifs with h1
  · exact le_mul_of_one_le_right ((X i).hw j) h1
  · exact h j

end PaperB.Isolation
