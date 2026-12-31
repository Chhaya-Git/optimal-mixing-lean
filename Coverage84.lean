module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Paper B, Section 6: log-concavity steps behind the tangent lemma

Everything is concrete: binomial weights on `Finset.range (n+1)`, an arbitrary
real sequence `a : ℕ → ℝ`, and the identities `P = (1-z)U + zV` and
`P' = d (V - U)` (with `d = n+1`) are *proved* rather than assumed.

* `tilt_cross` : the double-summation inequality for weights with an
  increasing likelihood ratio and a pair `a, b` with `a/b` nondecreasing.
* `binW_tp2`   : binomial weights have increasing likelihood ratio in `z`.
* `UV_cross`   : `U/V` is nondecreasing in `z` (cross-multiplied form).
* `binE_succ`  : `P_d = (1-z) U + z V` (condition on one draw).
* `hasDerivAt_binE` : `P_d' = d (V - U)` (marking one draw).
* `logSlope_eq`, `logSlope_antitone` : the signed logarithmic slope
  `d (V-U) / ((1-z)U + zV)` and its monotonicity.
* `log_tangent` : `log P(z) ≤ log P(z₀) + (P'/P)(z₀) (z - z₀)` for
  `z, z₀ ∈ (0,1]`, both signs of `z - z₀`, via the mean value theorem.
* `cross_of_logConcave` : the ratio condition from local log-concavity of a
  nonnegative nondecreasing sequence (zeros allowed below the support).
-/

namespace PaperB.Coverage84

/-! ## Abstract double-summation inequality -/

/-- If `w'/w` is nondecreasing on `s` and `a/b` is nondecreasing on `s`
(both in cross-multiplied form), then
`(∑ w a) (∑ w' b) ≤ (∑ w' a) (∑ w b)`. -/
theorem tilt_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (w w' a b : ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → w' i * w j ≤ w i * w' j)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → a i * b j ≤ a j * b i) :
    (∑ i ∈ s, w i * a i) * (∑ j ∈ s, w' j * b j)
      ≤ (∑ i ∈ s, w' i * a i) * (∑ j ∈ s, w j * b j) := by
  have hexp : (∑ i ∈ s, w i * a i) * (∑ j ∈ s, w' j * b j)
      - (∑ i ∈ s, w' i * a i) * (∑ j ∈ s, w j * b j)
      = ∑ i ∈ s, ∑ j ∈ s, (w i * w' j - w' i * w j) * (a i * b j) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsym : ∑ i ∈ s, ∑ j ∈ s, (w i * w' j - w' i * w j) * (a i * b j)
      = ∑ i ∈ s, ∑ j ∈ s, (w j * w' i - w' j * w i) * (a j * b i) := by
    rw [Finset.sum_comm]
  have hpair : ∑ i ∈ s, ∑ j ∈ s, ((w i * w' j - w' i * w j) * (a i * b j)
      + (w j * w' i - w' j * w i) * (a j * b i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    rcases le_total i j with h | h
    · have h1 := hw i hi j hj h
      have h2 := hab i hi j hj h
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · have h1 := hw j hj i hi h
      have h2 := hab j hj i hi h
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, ((w i * w' j - w' i * w j) * (a i * b j)
      + (w j * w' i - w' j * w i) * (a j * b i))
      = ∑ i ∈ s, ∑ j ∈ s, (w i * w' j - w' i * w j) * (a i * b j)
        + ∑ i ∈ s, ∑ j ∈ s, (w j * w' i - w' j * w i) * (a j * b i) := by
    simp only [Finset.sum_add_distrib]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (w i * w' j - w' i * w j) * (a i * b j) ≤ 0 := by
    linarith
  linarith

/-! ## Binomial weights -/

/-- Binomial weight `C(n,j) z^j (1-z)^(n-j)`. -/
def binW (n j : ℕ) (z : ℝ) : ℝ := (n.choose j : ℝ) * z ^ j * (1 - z) ^ (n - j)

/-- `E n c z = 𝔼 c_B` for `B ~ Bin(n, z)`. -/
def binE (n : ℕ) (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), binW n j z * c j

theorem pow_le_pow_nonneg_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ k : ℕ, x ^ k ≤ y ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_pow_nonneg_aux hx hxy k
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hm := mul_le_mul ih hxy hx (le_trans hxk ih)
    calc x ^ (k + 1) = x ^ k * x := by ring
      _ ≤ y ^ k * y := hm
      _ = y ^ (k + 1) := by ring

theorem binW_nonneg {n j : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ binW n j z := by
  unfold binW
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (by linarith) _)

/-- Increasing likelihood ratio of binomial weights in `z`. -/
theorem binW_tp2 (n : ℕ) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') (hz' : z' ≤ 1)
    {i j : ℕ} (hij : i ≤ j) :
    binW n i z' * binW n j z ≤ binW n i z * binW n j z' := by
  rcases lt_or_ge n j with hjn | hjn
  · have h0 : n.choose j = 0 := Nat.choose_eq_zero_of_lt hjn
    simp [binW, h0]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨m, rfl⟩ : ∃ m, n = i + k + m := ⟨n - (i + k), by omega⟩
    have e1 : i + k + m - i = k + m := by omega
    have e2 : i + k + m - (i + k) = m := by omega
    simp only [binW, e1, e2]
    have h1z : 0 ≤ 1 - z := by linarith
    have h1z' : 0 ≤ 1 - z' := by linarith
    have hzp : 0 ≤ z' := le_trans hz hzz
    have hbase : z * (1 - z') ≤ z' * (1 - z) := by nlinarith
    have hk := pow_le_pow_nonneg_aux (mul_nonneg hz h1z') hbase k
    have hA : 0 ≤ ((i + k + m).choose i : ℝ) * ((i + k + m).choose (i + k) : ℝ)
        * (z * z') ^ i * ((1 - z) * (1 - z')) ^ m :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (mul_nonneg hz hzp) _)) (pow_nonneg (mul_nonneg h1z h1z') _)
    calc _ = ((i + k + m).choose i : ℝ) * ((i + k + m).choose (i + k) : ℝ)
          * (z * z') ^ i * ((1 - z) * (1 - z')) ^ m * (z * (1 - z')) ^ k := by
            simp only [pow_add, mul_pow]
            ring
      _ ≤ ((i + k + m).choose i : ℝ) * ((i + k + m).choose (i + k) : ℝ)
          * (z * z') ^ i * ((1 - z) * (1 - z')) ^ m * (z' * (1 - z)) ^ k :=
            mul_le_mul_of_nonneg_left hk hA
      _ = _ := by
        simp only [pow_add, mul_pow]
        ring

theorem binE_nonneg (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binE n c x := by
  unfold binE
  exact Finset.sum_nonneg fun j _ => mul_nonneg (binW_nonneg hx hx1) (hc j)

theorem binE_sub (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    binE n (fun j => f j - g j) x = binE n f x - binE n g x := by
  simp only [binE, mul_sub, Finset.sum_sub_distrib]

theorem binE_zero (c : ℕ → ℝ) (x : ℝ) : binE 0 c x = c 0 := by
  simp [binE, binW]

theorem binE_pos (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (htop : 0 < a n)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 < binE n a x := by
  have hterm : binW n n x * a n ≤ binE n a x := by
    unfold binE
    exact Finset.single_le_sum (f := fun j => binW n j x * a j)
      (fun j _ => mul_nonneg (binW_nonneg hx.le hx1) (ha0 j)) (Finset.self_mem_range_succ n)
  have hb : binW n n x = x ^ n := by simp [binW]
  rw [hb] at hterm
  have : 0 < x ^ n * a n := mul_pos (pow_pos hx n) htop
  linarith

/-- Conditioning on one draw: `P = (1-z) U + z V`. -/
theorem binE_succ (n : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    binE (n + 1) c z = (1 - z) * binE n c z + z * binE n (fun j => c (j + 1)) z := by
  have hA : ∀ j ∈ Finset.range (n + 1), binW (n + 1) (j + 1) z * c (j + 1)
      = z * (binW n j z * c (j + 1))
        + (n.choose (j + 1) : ℝ) * z ^ (j + 1) * (1 - z) ^ (n - j) * c (j + 1) := by
    intro j _
    simp only [binW, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    ring
  have hB : ∑ j ∈ Finset.range (n + 1),
        (n.choose (j + 1) : ℝ) * z ^ (j + 1) * (1 - z) ^ (n - j) * c (j + 1)
      = (1 - z) * ∑ j ∈ Finset.range n, binW n (j + 1) z * c (j + 1) := by
    have h0 : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [Finset.sum_range_succ, h0, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : n - j = (n - (j + 1)) + 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [hj']
    simp only [binW]
    ring
  have h00 : binW (n + 1) 0 z = (1 - z) * binW n 0 z := by
    simp only [binW, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    ring
  simp only [binE]
  rw [Finset.sum_range_succ' (fun j => binW (n + 1) j z * c j) (n + 1),
    Finset.sum_congr rfl hA, Finset.sum_add_distrib, hB, ← Finset.mul_sum,
    Finset.sum_range_succ' (fun j => binW n j z * c j) n, h00]
  ring

/-- Marking one draw: `d/dz 𝔼 c_{Bin(n+1,z)} = (n+1) 𝔼 (c_{B+1} - c_B)`, `B ~ Bin(n,z)`. -/
theorem hasDerivAt_binE (n : ℕ) : ∀ (c : ℕ → ℝ) (z : ℝ),
    HasDerivAt (fun x => binE (n + 1) c x)
      (((n : ℝ) + 1) * binE n (fun j => c (j + 1) - c j) z) z := by
  induction n with
  | zero =>
    intro c z
    have hf : (fun x => binE (0 + 1) c x) = fun x => (1 - x) * c 0 + x * c 1 := by
      funext x
      rw [binE_succ]
      simp only [binE_zero, zero_add]
    rw [hf, binE_zero]
    have hid : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
    have h := ((hid.const_sub 1).mul_const (c 0)).add (hid.mul_const (c 1))
    convert h using 1
    simp only [Nat.cast_zero, zero_add]
    ring
  | succ n ih =>
    intro c z
    have hf : (fun x => binE (n + 1 + 1) c x)
        = fun x => (1 - x) * binE (n + 1) c x + x * binE (n + 1) (fun j => c (j + 1)) x := by
      funext x
      rw [binE_succ]
    rw [hf]
    have hid : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
    have h := ((hid.const_sub 1).mul (ih c z)).add (hid.mul (ih (fun j => c (j + 1)) z))
    convert h using 1
    have p1 : binE (n + 1) (fun j => c (j + 1) - c j) z
        = (1 - z) * binE n (fun j => c (j + 1) - c j) z
          + z * binE n (fun j => c (j + 1 + 1) - c (j + 1)) z :=
      binE_succ n (fun j => c (j + 1) - c j) z
    have p2 : binE (n + 1) (fun j => c (j + 1) - c j) z
        = binE (n + 1) (fun j => c (j + 1)) z - binE (n + 1) c z :=
      binE_sub (n + 1) (fun j => c (j + 1)) c z
    push_cast
    linear_combination ((n : ℝ) + 1) * p1 + p2

/-! ## Tilted `U/V` monotonicity -/

/-- `U(z) = 𝔼 a_B`, `V(z) = 𝔼 a_{B+1}`, `B ~ Bin(n,z)`: `U/V` is nondecreasing,
in the cross-multiplied form `U(z) V(z') ≤ U(z') V(z)` for `z ≤ z'`. -/
theorem UV_cross (n : ℕ) (a : ℕ → ℝ)
    (hcross : ∀ i j, i ≤ j → a i * a (j + 1) ≤ a j * a (i + 1))
    {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') (hz' : z' ≤ 1) :
    binE n a z * binE n (fun j => a (j + 1)) z'
      ≤ binE n a z' * binE n (fun j => a (j + 1)) z := by
  unfold binE
  exact tilt_cross (Finset.range (n + 1)) (fun j => binW n j z) (fun j => binW n j z')
    a (fun j => a (j + 1))
    (fun i _ j _ hij => binW_tp2 n hz hzz hz' hij) (fun i _ j _ hij => hcross i j hij)

/-- Ratio condition `a_i/a_{i+1} ≤ a_j/a_{j+1}` (cross-multiplied, `i ≤ j`) from
local log-concavity of a nonnegative nondecreasing sequence. -/
theorem cross_of_logConcave (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : ∀ j, a j ≤ a (j + 1))
    (hlc : ∀ j, a j * a (j + 1 + 1) ≤ a (j + 1) ^ 2) :
    ∀ i j, i ≤ j → a i * a (j + 1) ≤ a j * a (i + 1) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  rcases (ha0 i).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg (ha0 _) (ha0 _)
  · have hup : ∀ t, a i ≤ a (i + t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => exact le_trans ih (hmono (i + t))
    induction k with
    | zero => simp
    | succ k ih =>
      have e : i + (k + 1) = i + k + 1 := by omega
      rw [e]
      have hl := hlc (i + k)
      have pk : 0 < a (i + k) := lt_of_lt_of_le hpos (hup k)
      have pk1 : 0 < a (i + k + 1) := by
        have := hup (k + 1)
        rw [e] at this
        linarith
      have hm := mul_le_mul ih hl (mul_nonneg (ha0 _) (ha0 _)) (mul_nonneg (ha0 _) (ha0 _))
      have key : (a (i + k) * a (i + k + 1)) * (a i * a (i + k + 1 + 1))
          ≤ (a (i + k) * a (i + k + 1)) * (a (i + k + 1) * a (i + 1)) := by
        nlinarith [hm]
      exact le_of_mul_le_mul_left key (mul_pos pk pk1)

/-! ## Signed logarithmic slope -/

/-- Pure algebra: with `D = V - U ≥ 0`, `D' = V' - U' ≥ 0`, `z ≤ z'` and the tilt
inequality, the slope `c D / ((1-z)U + zV)` decreases. -/
theorem ratio_slope_le {U V U' V' z z' c : ℝ} (hc : 0 ≤ c) (hzz : z ≤ z')
    (hD : 0 ≤ V - U) (hD' : 0 ≤ V' - U') (htilt : U * V' ≤ U' * V)
    (hP : 0 < (1 - z) * U + z * V) (hP' : 0 < (1 - z') * U' + z' * V') :
    c * (V' - U') / ((1 - z') * U' + z' * V') ≤ c * (V - U) / ((1 - z) * U + z * V) := by
  have key : (V' - U') * ((1 - z) * U + z * V) ≤ (V - U) * ((1 - z') * U' + z' * V') := by
    nlinarith [mul_nonneg (sub_nonneg.2 hzz) (mul_nonneg hD hD')]
  rw [← sub_nonneg, div_sub_div _ _ (ne_of_gt hP) (ne_of_gt hP')]
  refine div_nonneg ?_ (le_of_lt (mul_pos hP hP'))
  nlinarith [mul_nonneg hc (sub_nonneg.2 key)]

/-- The logarithmic slope `P'/P` of `P = binE (n+1) a`, with `d = n+1`. -/
noncomputable def logSlope (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * binE n (fun j => a (j + 1) - a j) x / binE (n + 1) a x

/-- `P'/P = d (V - U) / ((1-z) U + z V)`. -/
theorem logSlope_eq (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    logSlope n a x = ((n : ℝ) + 1) * (binE n (fun j => a (j + 1)) x - binE n a x)
      / ((1 - x) * binE n a x + x * binE n (fun j => a (j + 1)) x) := by
  have hs : binE n (fun j => a (j + 1) - a j) x
      = binE n (fun j => a (j + 1)) x - binE n a x :=
    binE_sub n (fun j => a (j + 1)) a x
  unfold logSlope
  rw [hs, binE_succ]

theorem logSlope_antitone (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : ∀ j, a j ≤ a (j + 1))
    (hcross : ∀ i j, i ≤ j → a i * a (j + 1) ≤ a j * a (i + 1)) (htop : 0 < a (n + 1))
    {z z' : ℝ} (hz : 0 < z) (hzz : z ≤ z') (hz' : z' ≤ 1) :
    logSlope n a z' ≤ logSlope n a z := by
  have hz1 : z ≤ 1 := le_trans hzz hz'
  have hzp' : 0 < z' := lt_of_lt_of_le hz hzz
  have hP : 0 < binE (n + 1) a z := binE_pos (n + 1) a ha0 htop hz hz1
  have hP' : 0 < binE (n + 1) a z' := binE_pos (n + 1) a ha0 htop hzp' hz'
  have hΔ : 0 ≤ binE n (fun j => a (j + 1) - a j) z :=
    binE_nonneg n _ (fun j => sub_nonneg.2 (hmono j)) hz.le hz1
  have hΔ' : 0 ≤ binE n (fun j => a (j + 1) - a j) z' :=
    binE_nonneg n _ (fun j => sub_nonneg.2 (hmono j)) hzp'.le hz'
  have hs : binE n (fun j => a (j + 1) - a j) z
      = binE n (fun j => a (j + 1)) z - binE n a z :=
    binE_sub n (fun j => a (j + 1)) a z
  have hs' : binE n (fun j => a (j + 1) - a j) z'
      = binE n (fun j => a (j + 1)) z' - binE n a z' :=
    binE_sub n (fun j => a (j + 1)) a z'
  have htilt := UV_cross n a hcross hz.le hzz hz'
  rw [binE_succ] at hP hP'
  rw [hs] at hΔ
  rw [hs'] at hΔ'
  unfold logSlope
  rw [hs, hs', binE_succ, binE_succ]
  exact ratio_slope_le (by positivity) hzz hΔ hΔ' htilt hP hP'

theorem hasDerivAt_logBinE (n : ℕ) (a : ℕ → ℝ) {x : ℝ} (hx : 0 < binE (n + 1) a x) :
    HasDerivAt (fun y => Real.log (binE (n + 1) a y)) (logSlope n a x) x := by
  have h := (hasDerivAt_binE n a x).log (ne_of_gt hx)
  unfold logSlope
  exact h

/-! ## The log tangent inequality -/

/-- For `z, z₀ ∈ (0,1]` (either order),
`log P(z) ≤ log P(z₀) + (P'/P)(z₀) · (z - z₀)` with `P = binE (n+1) a`. -/
theorem log_tangent (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : ∀ j, a j ≤ a (j + 1))
    (hcross : ∀ i j, i ≤ j → a i * a (j + 1) ≤ a j * a (i + 1)) (htop : 0 < a (n + 1))
    {z z₀ : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hz₀ : 0 < z₀) (hz₀1 : z₀ ≤ 1) :
    Real.log (binE (n + 1) a z)
      ≤ Real.log (binE (n + 1) a z₀) + logSlope n a z₀ * (z - z₀) := by
  have hderiv : ∀ x, 0 < x → x ≤ 1 →
      HasDerivAt (fun y => Real.log (binE (n + 1) a y)) (logSlope n a x) x :=
    fun x hx hx1 => hasDerivAt_logBinE n a (binE_pos (n + 1) a ha0 htop hx hx1)
  have hanti : ∀ x y, 0 < x → x ≤ y → y ≤ 1 → logSlope n a y ≤ logSlope n a x :=
    fun x y hx hxy hy => logSlope_antitone n a ha0 hmono hcross htop hx hxy hy
  rcases lt_trichotomy z₀ z with h | h | h
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun y => Real.log (binE (n + 1) a y)) (logSlope n a) h
      (by
        intro x hx
        exact (hderiv x (lt_of_lt_of_le hz₀ hx.1) (le_trans hx.2 hz1)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans hz₀ hx.1) (le_trans hx.2.le hz1))
    have hsl : logSlope n a c ≤ logSlope n a z₀ :=
      hanti z₀ c hz₀ hc.1.le (le_trans hc.2.le hz1)
    have hpos : 0 < z - z₀ := sub_pos.2 h
    have hcs' : logSlope n a c * (z - z₀)
        = Real.log (binE (n + 1) a z) - Real.log (binE (n + 1) a z₀) := by
      rw [eq_div_iff hpos.ne'] at hcs
      exact hcs
    nlinarith [mul_le_mul_of_nonneg_right hsl hpos.le]
  · subst h
    simp
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun y => Real.log (binE (n + 1) a y)) (logSlope n a) h
      (by
        intro x hx
        exact (hderiv x (lt_of_lt_of_le hz hx.1) (le_trans hx.2 hz₀1)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans hz hx.1) (le_trans hx.2.le hz₀1))
    have hsl : logSlope n a z₀ ≤ logSlope n a c :=
      hanti c z₀ (lt_trans hz hc.1) hc.2.le hz₀1
    have hpos : 0 < z₀ - z := sub_pos.2 h
    have hcs' : logSlope n a c * (z₀ - z)
        = Real.log (binE (n + 1) a z₀) - Real.log (binE (n + 1) a z) := by
      rw [eq_div_iff hpos.ne'] at hcs
      exact hcs
    nlinarith [mul_le_mul_of_nonneg_right hsl hpos.le]

/-- Same tangent inequality from local log-concavity of `a`, with the slope written
as `d (V - U) / ((1-z₀) U + z₀ V)`, `d = n + 1`, `U = 𝔼 a_B`, `V = 𝔼 a_{B+1}`,
`B ~ Bin(d-1, z₀)`. -/
theorem log_tangent_of_logConcave (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : ∀ j, a j ≤ a (j + 1))
    (hlc : ∀ j, a j * a (j + 1 + 1) ≤ a (j + 1) ^ 2) (htop : 0 < a (n + 1))
    {z z₀ : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hz₀ : 0 < z₀) (hz₀1 : z₀ ≤ 1) :
    Real.log (binE (n + 1) a z)
      ≤ Real.log (binE (n + 1) a z₀)
        + ((n : ℝ) + 1) * (binE n (fun j => a (j + 1)) z₀ - binE n a z₀)
          / ((1 - z₀) * binE n a z₀ + z₀ * binE n (fun j => a (j + 1)) z₀) * (z - z₀) := by
  rw [← logSlope_eq]
  exact log_tangent n a ha0 hmono (cross_of_logConcave a ha0 hmono hlc) htop
    hz hz1 hz₀ hz₀1

end PaperB.Coverage84

#print axioms PaperB.Coverage84.tilt_cross
#print axioms PaperB.Coverage84.binW_tp2
#print axioms PaperB.Coverage84.binE_succ
#print axioms PaperB.Coverage84.hasDerivAt_binE
#print axioms PaperB.Coverage84.UV_cross
#print axioms PaperB.Coverage84.cross_of_logConcave
#print axioms PaperB.Coverage84.ratio_slope_le
#print axioms PaperB.Coverage84.logSlope_antitone
#print axioms PaperB.Coverage84.hasDerivAt_logBinE
#print axioms PaperB.Coverage84.log_tangent
#print axioms PaperB.Coverage84.log_tangent_of_logConcave
