module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Paper B, Penalty 87: the single-coordinate comparison

Setting. `α` is a finite alphabet (it may contain a blank letter), `p : α → ℝ` is a
nonnegative probability vector, and draws are independent with law `p`.
A state is a vector of counts `c : α → ℕ`. `expect p d G c` is the expectation of
`G` evaluated at the counts obtained from the initial counts `c` after `d` further
independent draws; it is defined by recursion on the number of draws.

Fix a letter `i`. For a nonnegative payoff `F` that is nondecreasing under adding any
letter and invariant under adding `i` (so it depends only on the other counts), with
`N_i` the number of `i`s among the new draws, the main theorem
`PaperB.Penalty87.single_coord_comparison` states

  `d * p i * (1 - p i)^(d-1) * E[1_{N_i ≥ 1} F] ≤ E[1_{N_i = 1} F]`.

No hypothesis on `p i` beyond being part of a probability vector is used, so the
cases `p i = 0` and `p i = 1` are included.

Proof. Let `T` be the unnormalised one-step operator over letters other than `i`
(`offStep`), of total mass `b = 1 - p i`. Then
* `E[1_{N_i = 1} F] = d * p i * T^(d-1) F`        (`expect_indEq_before`),
* `b^d * E[F] ≤ T^d F`                          (`expect_le_offStep`),
* `b^(d-1) * E[1_{N_i ≥ 1} F] ≤ T^(d-1) F`        (`expect_indGe_before`),
all by induction on the number of draws, using `T G ≥ b G` for monotone `G`.
-/

namespace PaperB.Penalty87

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Add one occurrence of the letter `a` to the count vector `c`. -/
def addLetter (c : α → ℕ) (a : α) : α → ℕ := Function.update c a (c a + 1)

/-- Expectation of `G` at the final counts after `d` further independent draws with
law `p`, starting from the count vector `c`. -/
noncomputable def expect (p : α → ℝ) : ℕ → ((α → ℕ) → ℝ) → (α → ℕ) → ℝ
  | 0, G, c => G c
  | d + 1, G, c => ∑ a, p a * expect p d G (addLetter c a)

/-- The `k`-th iterate of the unnormalised one-step operator over letters other
than `i`: `T G c = ∑_{a ≠ i} p a * G (c + e_a)`. -/
noncomputable def offStep (p : α → ℝ) (i : α) : ℕ → ((α → ℕ) → ℝ) → (α → ℕ) → ℝ
  | 0, G, c => G c
  | k + 1, G, c => ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter c a)

/-- `G` is nondecreasing under adding any letter. -/
def AddMonotone (G : (α → ℕ) → ℝ) : Prop := ∀ c a, G c ≤ G (addLetter c a)

/-- `G` is invariant under adding the letter `i`. -/
def AddInvariant (i : α) (G : (α → ℕ) → ℝ) : Prop := ∀ c, G (addLetter c i) = G c

/-- `1_{c i = m} * F c`. -/
def indEq (i : α) (m : ℕ) (F : (α → ℕ) → ℝ) : (α → ℕ) → ℝ :=
  fun c => if c i = m then F c else 0

/-- `1_{c i ≥ m} * F c`. -/
def indGe (i : α) (m : ℕ) (F : (α → ℕ) → ℝ) : (α → ℕ) → ℝ :=
  fun c => if m ≤ c i then F c else 0

/-! ### Count vectors -/

omit [Fintype α] in
lemma addLetter_self(c : α → ℕ) (a : α) : addLetter c a a = c a + 1 := by
  simp [addLetter]

omit [Fintype α] in
lemma addLetter_ne(c : α → ℕ) {a b : α} (h : a ≠ b) : addLetter c a b = c b := by
  unfold addLetter
  rw [Function.update_apply, ite_eq_right (Ne.symm h)]

omit [Fintype α] in
lemma le_addLetter(c : α → ℕ) (a b : α) : c b ≤ addLetter c a b := by
  by_cases h : a = b
  · subst h
    rw [addLetter_self]
    omega
  · rw [addLetter_ne c h]

omit [Fintype α] in
lemma addLetter_comm(c : α → ℕ) (a b : α) :
    addLetter (addLetter c a) b = addLetter (addLetter c b) a := by
  funext x
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · subst hxa; subst hxb; rfl
  · subst hxa
    rw [addLetter_self, addLetter_ne _ (Ne.symm hxb), addLetter_ne _ (Ne.symm hxb),
      addLetter_self]
  · subst hxb
    rw [addLetter_ne _ (Ne.symm hxa), addLetter_self, addLetter_self,
      addLetter_ne _ (Ne.symm hxa)]
  · rw [addLetter_ne _ (Ne.symm hxb), addLetter_ne _ (Ne.symm hxa),
      addLetter_ne _ (Ne.symm hxa), addLetter_ne _ (Ne.symm hxb)]

/-! ### Basic facts on the recursions -/

/-- Sanity check: `expect` integrates against a probability measure. -/
theorem expect_const_one (p : α → ℝ) (hp1 : ∑ a, p a = 1) :
    ∀ d c, expect p d (fun _ => 1) c = 1 := by
  intro d
  induction d with
  | zero => intro c; rfl
  | succ d ih =>
    intro c
    show ∑ a, p a * expect p d (fun _ => 1) (addLetter c a) = 1
    simp only [ih, mul_one, hp1]

lemma expect_succ (p : α → ℝ) (i : α) (d : ℕ) (G : (α → ℕ) → ℝ) (c : α → ℕ) :
    expect p (d + 1) G c = p i * expect p d G (addLetter c i)
      + ∑ a ∈ univ.erase i, p a * expect p d G (addLetter c a) :=
  (add_sum_erase univ (fun a => p a * expect p d G (addLetter c a)) (mem_univ i)).symm

lemma mass_off (p : α → ℝ) (i : α) (hp1 : ∑ a, p a = 1) :
    ∑ a ∈ univ.erase i, p a = 1 - p i := by
  have := add_sum_erase univ p (mem_univ i)
  linarith

lemma one_sub_nonneg_of_prob (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) : 0 ≤ 1 - p i := by
  rw [← mass_off p i hp1]
  exact sum_nonneg fun a _ => hp0 a

lemma offStep_invariant (p : α → ℝ) (i : α) {G : (α → ℕ) → ℝ} (hG : AddInvariant i G) :
    ∀ k c, offStep p i k G (addLetter c i) = offStep p i k G c := by
  intro k
  induction k with
  | zero => intro c; exact hG c
  | succ k ih =>
    intro c
    show ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter (addLetter c i) a)
      = ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter c a)
    refine sum_congr rfl fun a _ => ?_
    rw [addLetter_comm c i a, ih]

lemma offStep_mono (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a) {G : (α → ℕ) → ℝ}
    (hG : AddMonotone G) : ∀ k, AddMonotone (offStep p i k G) := by
  intro k
  induction k with
  | zero => intro c a; exact hG c a
  | succ k ih =>
    intro c b
    show ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter c a)
      ≤ ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter (addLetter c b) a)
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp0 a)
    rw [addLetter_comm c b a]
    exact ih _ _

/-- `T G ≥ b G` for monotone `G`, where `b = 1 - p i` is the mass of `T`. -/
lemma offStep_step_ge (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {G : (α → ℕ) → ℝ} (hG : AddMonotone G) (k : ℕ) (c : α → ℕ) :
    (1 - p i) * offStep p i k G c ≤ offStep p i (k + 1) G c := by
  show _ ≤ ∑ a ∈ univ.erase i, p a * offStep p i k G (addLetter c a)
  rw [← mass_off p i hp1, sum_mul]
  exact sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (offStep_mono p i hp0 hG k c a) (hp0 a)

/-! ### Indicator payoffs -/

lemma expect_indEq_eq_zero (p : α → ℝ) (i : α) (m : ℕ) (F : (α → ℕ) → ℝ) :
    ∀ d c, m < c i → expect p d (indEq i m F) c = 0 := by
  intro d
  induction d with
  | zero =>
    intro c h
    show (if c i = m then F c else 0) = 0
    rw [ite_eq_right (by omega)]
  | succ d ih =>
    intro c h
    show ∑ a, p a * expect p d (indEq i m F) (addLetter c a) = 0
    refine sum_eq_zero fun a _ => ?_
    rw [ih _ (lt_of_lt_of_le h (le_addLetter c a i)), mul_zero]

lemma expect_indGe_of_le (p : α → ℝ) (i : α) (m : ℕ) (F : (α → ℕ) → ℝ) :
    ∀ d c, m ≤ c i → expect p d (indGe i m F) c = expect p d F c := by
  intro d
  induction d with
  | zero =>
    intro c h
    show (if m ≤ c i then F c else 0) = F c
    rw [ite_eq_left h]
  | succ d ih =>
    intro c h
    show ∑ a, p a * expect p d (indGe i m F) (addLetter c a)
      = ∑ a, p a * expect p d F (addLetter c a)
    refine sum_congr rfl fun a _ => ?_
    rw [ih _ (le_trans h (le_addLetter c a i))]

/-- Once the count of `i` has reached its target, only non-`i` draws contribute. -/
lemma expect_indEq_at (p : α → ℝ) (i : α) (m : ℕ) (F : (α → ℕ) → ℝ) :
    ∀ d c, c i = m → expect p d (indEq i m F) c = offStep p i d F c := by
  intro d
  induction d with
  | zero =>
    intro c h
    show (if c i = m then F c else 0) = F c
    rw [ite_eq_left h]
  | succ d ih =>
    intro c h
    rw [expect_succ p i,
      expect_indEq_eq_zero p i m F d _ (by rw [addLetter_self]; omega), mul_zero, zero_add]
    show _ = ∑ a ∈ univ.erase i, p a * offStep p i d F (addLetter c a)
    refine sum_congr rfl fun a ha => ?_
    rw [ih _ (by rw [addLetter_ne c (ne_of_mem_erase ha)]; exact h)]

/-- `E[1_{N_i = 1} F] = d * p i * T^(d-1) F`. -/
theorem expect_indEq_before (p : α → ℝ) (i : α) (m : ℕ) (F : (α → ℕ) → ℝ)
    (hinv : AddInvariant i F) :
    ∀ d c, c i + 1 = m →
      expect p (d + 1) (indEq i m F) c = ((d : ℝ) + 1) * p i * offStep p i d F c := by
  intro d
  induction d with
  | zero =>
    intro c h
    rw [expect_succ p i, expect_indEq_at p i m F 0 _ (by rw [addLetter_self]; exact h),
      offStep_invariant p i hinv]
    have hz : ∑ a ∈ univ.erase i, p a * expect p 0 (indEq i m F) (addLetter c a) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      show p a * (if addLetter c a i = m then F (addLetter c a) else 0) = 0
      rw [addLetter_ne c (ne_of_mem_erase ha), ite_eq_right (by omega), mul_zero]
    rw [hz]
    push_cast
    ring
  | succ d ih =>
    intro c h
    rw [expect_succ p i, expect_indEq_at p i m F (d + 1) _ (by rw [addLetter_self]; exact h),
      offStep_invariant p i hinv]
    have hs : ∑ a ∈ univ.erase i, p a * expect p (d + 1) (indEq i m F) (addLetter c a)
        = ((d : ℝ) + 1) * p i * offStep p i (d + 1) F c := by
      show _ = ((d : ℝ) + 1) * p i
        * ∑ a ∈ univ.erase i, p a * offStep p i d F (addLetter c a)
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [ih _ (by rw [addLetter_ne c (ne_of_mem_erase ha)]; exact h)]
      ring
    rw [hs]
    push_cast
    ring

/-- `b^d * E[F] ≤ T^d F` with `b = 1 - p i`. -/
theorem expect_le_offStep (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (F : (α → ℕ) → ℝ) (hmono : AddMonotone F) (hinv : AddInvariant i F) :
    ∀ d c, (1 - p i) ^ d * expect p d F c ≤ offStep p i d F c := by
  have hb0 := one_sub_nonneg_of_prob p i hp0 hp1
  have hpi := hp0 i
  intro d
  induction d with
  | zero =>
    intro c
    show (1 - p i) ^ 0 * F c ≤ F c
    rw [pow_zero, one_mul]
  | succ d ih =>
    intro c
    rw [expect_succ p i]
    have h1 : (1 - p i) ^ d * expect p d F (addLetter c i) ≤ offStep p i d F c := by
      rw [← offStep_invariant p i hinv d c]
      exact ih _
    have h2 : ∑ a ∈ univ.erase i, p a * ((1 - p i) ^ d * expect p d F (addLetter c a))
        ≤ offStep p i (d + 1) F c :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hp0 a)
    have h3 := offStep_step_ge p i hp0 hp1 hmono d c
    have e : (1 - p i) ^ (d + 1) * (p i * expect p d F (addLetter c i)
        + ∑ a ∈ univ.erase i, p a * expect p d F (addLetter c a))
        = p i * (1 - p i) * ((1 - p i) ^ d * expect p d F (addLetter c i))
          + (1 - p i) * ∑ a ∈ univ.erase i, p a * ((1 - p i) ^ d * expect p d F (addLetter c a)) := by
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun a _ => by ring
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hpi hb0)
    have k2 := mul_le_mul_of_nonneg_left h2 hb0
    have k3 := mul_le_mul_of_nonneg_left h3 hpi
    linarith

/-- `b^(d-1) * E[1_{N_i ≥ 1} F] ≤ T^(d-1) F` with `b = 1 - p i`. -/
theorem expect_indGe_before (p : α → ℝ) (i : α) (m : ℕ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (F : (α → ℕ) → ℝ) (hF0 : ∀ c, 0 ≤ F c) (hmono : AddMonotone F)
    (hinv : AddInvariant i F) :
    ∀ d c, c i + 1 = m →
      (1 - p i) ^ d * expect p (d + 1) (indGe i m F) c ≤ offStep p i d F c := by
  have hb0 := one_sub_nonneg_of_prob p i hp0 hp1
  have hpi := hp0 i
  intro d
  induction d with
  | zero =>
    intro c h
    rw [pow_zero, one_mul, expect_succ p i]
    have hz : ∑ a ∈ univ.erase i, p a * expect p 0 (indGe i m F) (addLetter c a) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      show p a * (if m ≤ addLetter c a i then F (addLetter c a) else 0) = 0
      rw [addLetter_ne c (ne_of_mem_erase ha), ite_eq_right (by omega), mul_zero]
    rw [hz, add_zero]
    show p i * (if m ≤ addLetter c i i then F (addLetter c i) else 0) ≤ F c
    rw [ite_eq_left (by rw [addLetter_self]; omega), hinv]
    have := mul_nonneg hb0 (hF0 c)
    show p i * F c ≤ F c
    linarith
  | succ d ih =>
    intro c h
    rw [expect_succ p i, expect_indGe_of_le p i m F (d + 1) _ (by rw [addLetter_self]; omega)]
    have h1 : (1 - p i) ^ (d + 1) * expect p (d + 1) F (addLetter c i)
        ≤ offStep p i (d + 1) F c := by
      rw [← offStep_invariant p i hinv (d + 1) c]
      exact expect_le_offStep p i hp0 hp1 F hmono hinv (d + 1) _
    have h2 : ∑ a ∈ univ.erase i,
          p a * ((1 - p i) ^ d * expect p (d + 1) (indGe i m F) (addLetter c a))
        ≤ offStep p i (d + 1) F c :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (ih _ (by rw [addLetter_ne c (ne_of_mem_erase ha)]; exact h)) (hp0 a)
    have e : (1 - p i) ^ (d + 1) * (p i * expect p (d + 1) F (addLetter c i)
        + ∑ a ∈ univ.erase i, p a * expect p (d + 1) (indGe i m F) (addLetter c a))
        = p i * ((1 - p i) ^ (d + 1) * expect p (d + 1) F (addLetter c i))
          + (1 - p i) * ∑ a ∈ univ.erase i,
              p a * ((1 - p i) ^ d * expect p (d + 1) (indGe i m F) (addLetter c a)) := by
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun a _ => by ring
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left h1 hpi
    have k2 := mul_le_mul_of_nonneg_left h2 hb0
    linarith

/-! ### Main theorem -/

/-- **Single-coordinate comparison.** From initial counts `c`, after `d` independent
draws with law `p`, with `N_i` the number of new draws equal to `i`:
`d * p_i * (1 - p_i)^(d-1) * E[1_{N_i ≥ 1} F] ≤ E[1_{N_i = 1} F]`
for every nonnegative `F` that is nondecreasing under adding any letter and invariant
under adding `i`. Valid for all `p i ∈ [0, 1]`, including the endpoints. -/
theorem single_coord_comparison (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (F : (α → ℕ) → ℝ) (hF0 : ∀ c, 0 ≤ F c) (hmono : AddMonotone F)
    (hinv : AddInvariant i F) (d : ℕ) (c : α → ℕ) :
    (d : ℝ) * p i * (1 - p i) ^ (d - 1) * expect p d (indGe i (c i + 1) F) c
      ≤ expect p d (indEq i (c i + 1) F) c := by
  cases d with
  | zero =>
    show (((0 : ℕ) : ℝ)) * p i * (1 - p i) ^ (0 - 1) * _ ≤ (if c i = c i + 1 then F c else 0)
    rw [ite_eq_right (by omega), Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  | succ n =>
    rw [expect_indEq_before p i (c i + 1) F hinv n c rfl, Nat.add_sub_cancel]
    have hC := expect_indGe_before p i (c i + 1) hp0 hp1 F hF0 hmono hinv n c rfl
    have hk : 0 ≤ ((n : ℝ) + 1) * p i := mul_nonneg (Nat.cast_add_one_pos n).le (hp0 i)
    push_cast
    calc ((n : ℝ) + 1) * p i * (1 - p i) ^ n * expect p (n + 1) (indGe i (c i + 1) F) c
        = ((n : ℝ) + 1) * p i * ((1 - p i) ^ n * expect p (n + 1) (indGe i (c i + 1) F) c) := by
          ring
      _ ≤ ((n : ℝ) + 1) * p i * offStep p i n F c := mul_le_mul_of_nonneg_left hC hk

/-- The comparison from the zero count vector, with explicit indicator payoffs. -/
theorem single_coord_comparison_zero (p : α → ℝ) (i : α) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (F : (α → ℕ) → ℝ) (hF0 : ∀ c, 0 ≤ F c) (hmono : AddMonotone F)
    (hinv : AddInvariant i F) (d : ℕ) :
    (d : ℝ) * p i * (1 - p i) ^ (d - 1) * expect p d (fun c => if 1 ≤ c i then F c else 0) 0
      ≤ expect p d (fun c => if c i = 1 then F c else 0) 0 :=
  single_coord_comparison p i hp0 hp1 F hF0 hmono hinv d 0

end PaperB.Penalty87

#print axioms PaperB.Penalty87.single_coord_comparison
#print axioms PaperB.Penalty87.single_coord_comparison_zero
#print axioms PaperB.Penalty87.expect_indEq_before
#print axioms PaperB.Penalty87.expect_indGe_before
#print axioms PaperB.Penalty87.expect_le_offStep
#print axioms PaperB.Penalty87.expect_const_one
