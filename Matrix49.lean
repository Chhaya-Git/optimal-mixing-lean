module
public import Restore49

@[expose] public section

/-! Bounds for products of finite matrices in the Euclidean norm.
All contractions below are stated in terms of sums of squares. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Series48 Resolve45
namespace Matrix49
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {A B Z : V → V → ℝ} {a b : ℝ}

/- Weighted Cauchy-Schwarz for a row of nonnegative weights. -/
omit [Fintype V] in
lemma row (S : Finset V) (p f : V → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x) :
    (∑ x ∈ S, p x * f x)^2 ≤ (∑ x ∈ S, p x) * ∑ x ∈ S, p x * f x^2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul S hp
    (fun x h => mul_nonneg (hp x h) (sq_nonneg _)) (fun _ _ => by exact le_of_eq (by ring))

theorem schur (hp : ∀ x y, 0 ≤ A x y) (ha : 0 ≤ a)
    (hr : ∀ x, ∑ y, A x y ≤ a) (hc : ∀ y, ∑ x, A x y ≤ a) :
    contraction A a := by
  intro f
  calc
    _ ≤ ∑ x, a * ∑ y, A x y * (f y)^2 := sum_le_sum fun x _ =>
      (row _ _ _ (fun y _ => hp x y)).trans
        (mul_le_mul_of_nonneg_right (hr x) (sum_nonneg fun y _ => mul_nonneg (hp _ _) (sq_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq a, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ha
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc y) (sq_nonneg _)

def prod (A B : V → V → ℝ) (x y : V) := ∑ z, A x z * B z y

lemma transform (f : V → ℝ) (x : V) :
    ∑ y, prod A B x y * f y = ∑ z, A x z * ∑ y, B z y * f y := by
  simp only [prod, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem compose (ha : contraction A a) (hb : contraction B b) :
    contraction (prod A B) (a*b) := by
  intro f
  simp_rw [transform, mul_pow, mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _))

theorem quadratic (ha : 0 ≤ a) (hc : contraction A a) (f : V → ℝ) :
    (∑ x, f x * ∑ y, A x y * f y) ≤ a * ∑ x, f x^2 := by
  apply le_of_sq_le_sq _ (mul_nonneg ha (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_mul_sq_le_sq_mul_sq univ f (fun x => ∑ y, A x y * f y)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hc f) (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (by ring)

/-- The resolvent has operator norm at most two. -/
theorem inverse (hz : Resolvent A Z) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hc : contraction A a) : contraction Z 2 := by
  intro f
  let g x := ∑ y, Z x y * f y
  have fixed (x : V) : g x = f x + ∑ z, A x z * g z := by
    change _ = f x + ∑ z, A x z * ∑ y, Z z y * f y
    rw [← transform]
    unfold g
    conv_lhs => arg 2; ext y; rw [hz.left]
    simp [add_mul, ite_mul, sum_add_distrib, prod]
  have bound (x : V) :
      g x ^ 2 ≤ 2 * f x ^ 2 + 2 * (∑ z, A x z * g z)^2 := by
    conv_lhs => rw [fixed x]
    nlinarith only [sq_nonneg (f x - ∑ z, A x z * g z)]
  have h := sum_le_sum (s:=univ) fun x _ => bound x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have h' := (hc g).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha ha' 2)
    (sum_nonneg fun _ _ => sq_nonneg _))
  change ∑ x, g x^2 ≤ (2:ℝ)^2 * ∑ x, f x^2
  linarith only [h,h']

theorem tail_bound (hz : Resolvent A Z) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hc : contraction A a) (k : ℕ) : contraction (tail A Z k) (2*a^k) := by
  induction k with
  | zero => simpa [tail] using inverse hz ha ha' hc
  | succ k ih =>
    rw [show 2 * a^(k+1) = a * (2 * a^k) by ring]
    exact compose hc ih

lemma commute (A : V → V → ℝ) (k : ℕ) (x y : V) :
    prod A (front A k) x y = prod (front A k) A x y := by
  induction k generalizing x y with
  | zero => simp [prod, front]
  | succ k ih =>
    have eq (u v : V) : front A (k+1) u v =
        (if u = v then 1 else 0) + prod (front A k) A u v :=
      congrArg ((if u = v then (1:ℝ) else 0) + ·) (ih u v)
    unfold prod
    conv_lhs => arg 2; ext z; rw [eq]
    conv_rhs => arg 2; ext z; rw [front]
    simp only [mul_add, add_mul, mul_ite, ite_mul, sum_add_distrib, sum_ite_eq', sum_ite_eq,
      mem_univ, ite_true, mul_one, one_mul, zero_mul, mul_zero, prod, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm (s:=univ) (t:=univ)]

lemma front_sym (h : ∀ x y, A x y = A y x) (k : ℕ) (x y : V) :
    front A k x y = front A k y x := by
  induction k generalizing x y with
  | zero => simp [front]
  | succ k ih =>
    have eq : (if x = y then (1:ℝ) else 0) = (if y = x then 1 else 0) := by by_cases e : x = y <;> simp [e, eq_comm]
    rw [front, front, eq]
    refine congrArg ((if y = x then (1:ℝ) else 0) + ·) ?_
    refine (commute A k x y).trans ?_
    exact sum_congr rfl fun z _ => by rw [ih x z, h z y, mul_comm]

end Matrix49
#print axioms Matrix49.schur
#print axioms Matrix49.tail_bound
#print axioms Matrix49.front_sym
