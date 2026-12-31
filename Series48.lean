module
public import Rate48

@[expose] public section

/-! A finite resolvent expansion. We majorise the first k walk matrices
entrywise and bound the remainder in the Euclidean norm of each column. -/
noncomputable section
open scoped Classical
open Real Finset Resolve45
namespace Series48
variable {V : Type*} [Fintype V]

def front (M : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | k+1, x, z => (if x = z then 1 else 0) + ∑ y, M x y * front M k y z

def tail (M Z : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, z => Z x z
  | k+1, x, z => ∑ y, M x y * tail M Z k y z

variable {M D Z : V → V → ℝ} {ρ c : ℝ}

lemma front_nn (hD : ∀ x y, 0 ≤ D x y) (k : ℕ) (x z : V) :
    0 ≤ front D k x z := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [front]
    exact add_nonneg (by split_ifs <;> norm_num)
      (sum_nonneg fun y _ => mul_nonneg (hD _ _) (ih y))

lemma row (hD : ∀ x y, 0 ≤ D x y) (hc : 0 ≤ c) (hrow : ∀ x, ∑ y, D x y ≤ c)
    (k : ℕ) (x : V) : ∑ z, front D k x z ≤ ∑ i ∈ range k, c^i := by
  induction k generalizing x with
  | zero => simp [front]
  | succ k ih =>
    simp only [front, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm, sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    simp only [← mul_sum]
    refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hD x y)) ?_
    rw [← sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hrow x) (by positivity)

theorem split (hM : ∀ x y, 0 ≤ M x y) (hD : ∀ x y, M x y ≤ D x y)
    (hr : Resolvent M Z) (k : ℕ) (x z : V) :
    Z x z ≤ front D k x z + tail M Z k x z := by
  induction k generalizing x with
  | zero => simp [front, tail]
  | succ k ih =>
    calc
      _ = (if x = z then 1 else 0) + ∑ y, M x y * Z y z := hr.left x z
      _ ≤ (if x = z then 1 else 0) + ∑ y, M x y *
          (front D k y z + tail M Z k y z) :=
        add_le_add le_rfl (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hM x y))
      _ ≤ _ := by
        simp only [front, tail, mul_add, sum_add_distrib, ← add_assoc]
        exact add_le_add (add_le_add le_rfl (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hD x y)
            (front_nn (fun i j => (hM i j).trans (hD i j)) k y z))) le_rfl

def contraction (M : V → V → ℝ) (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∑ x, (∑ y, M x y * f y)^2) ≤ ρ^2 * ∑ x, (f x)^2

theorem base (hr : Resolvent M Z) (hρ : 0 ≤ ρ) (hs : ρ ≤ 1/2)
    (h : contraction M ρ) (z : V) : (∑ x, Z x z ^ 2) ≤ 4 := by
  have he x : (∑ y, M x y * Z y z)^2 = Z x z ^ 2 - 2 * (if x = z then Z x z else 0)
      + (if x = z then 1 else 0) := by
    have h₁ : ∑ y, M x y * Z y z = Z x z - (if x = z then 1 else 0) := by
      linarith [hr.left x z]
    rw [h₁]
    split_ifs <;> ring
  have hu := (h (fun y => Z y z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hs 2)
      (sum_nonneg fun y _ => sq_nonneg _))
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at hu
  linarith only [hu, hr.upper z z]

theorem tail_sq (hr : Resolvent M Z) (hρ : 0 ≤ ρ) (hs : ρ ≤ 1/2)
    (h : contraction M ρ) (k : ℕ) (z : V) :
    (∑ x, (tail M Z k x z)^2) ≤ (2*ρ^k)^2 := by
  induction k with
  | zero => simpa [tail, show (2:ℝ)^2 = 4 by norm_num] using base hr hρ hs h z
  | succ k ih =>
    refine (h (fun y => tail M Z k y z)).trans
      ((mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)).trans_eq ?_)
    ring

theorem bound (hM : ∀ x y, 0 ≤ M x y) (hD : ∀ x y, M x y ≤ D x y)
    (hr : Resolvent M Z) (hρ : 0 ≤ ρ) (hs : ρ ≤ 1/2)
    (h : contraction M ρ) (k : ℕ) (x z : V) :
    Z x z / (∑ y, Z x y) ≤ front D k x z + 2*ρ^k := by
  have h1 : 1 ≤ ∑ y, Z x y := by
    have hxx := hr.left x x
    rw [ite_eq_left rfl] at hxx
    refine le_trans ?_ (single_le_sum (f := fun y => Z x y)
      (fun y _ => hr.nn x y) (mem_univ x))
    exact hxx.symm ▸ le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (hM x y) (hr.nn y x))
  refine (div_le_self (hr.nn _ _) h1).trans ((split hM hD hr k x z).trans
    (add_le_add le_rfl ?_))
  exact le_of_sq_le_sq ((single_le_sum (f := fun i => tail M Z k i z ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ x)).trans (tail_sq hr hρ hs h k z)) (by positivity)

end Series48
#print axioms Series48.bound
#print axioms Series48.row
