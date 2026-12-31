module
public import Mathlib

@[expose] public section

/-!
# Green44: deterministic matrix lemmas of `Weights.tex`, first subsection

Finite index set `V`, kernels as plain functions `V → V → ℝ`, identity written as
`if x = y then 1 else 0`.  No spectral input: only nonnegativity, the resolvent
identities `Z = I + L Z = I + Z L`, symmetry and row/entry hypotheses.

* `nonpos_of_le_kernel` : maximum principle, `f ≤ L f` and `Z = I + Z L`, `Z ≥ 0` give `f ≤ 0`.
* `compare_column`      : one-column comparison `W · y ≤ c Z · y` from boundary data.
* `sensitivity`         : edit inside `B` gives `W ≤ K² A Z` entrywise (no walk counting).
* `inside_of_entry_bounds`, `sensitivity_of_entry_bounds` : `A = 2/λ` from `W ≤ 2`, `Z ≥ λ` on `B`.
* `normalized_compare`, `edit_ratio` : two-sided comparison of normalised rows `m^x_z`.
* `mass_bound`, `mass_bound_normalized` : the row mass bound `(eq:mass)`.
-/

open Finset

namespace Green44

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum principle: if `Z ≥ 0`, `Z = I + Z L` and `f ≤ L f` pointwise then `f ≤ 0`. -/
theorem nonpos_of_le_kernel (L Z : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (f : V → ℝ) (hf : ∀ x, f x ≤ ∑ z, L x z * f z) (w : V) : f w ≤ 0 := by
  have h1 : ∑ x, Z w x * f x ≤ ∑ x, Z w x * ∑ z, L x z * f z :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hZ w x)
  have h2 : ∑ x, Z w x * ∑ z, L x z * f z = ∑ z, Z w z * f z - f w := by
    calc ∑ x, Z w x * ∑ z, L x z * f z
        = ∑ z, (∑ x, Z w x * L x z) * f z := by
          simp_rw [mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
          ring
      _ = ∑ z, (Z w z * f z - (if w = z then f z else 0)) := by
          refine sum_congr rfl fun z _ => ?_
          rw [hZL w z]
          split_ifs <;> ring
      _ = ∑ z, Z w z * f z - f w := by
          rw [sum_sub_distrib]
          simp
  linarith

/-- One-column comparison.  Fix a source `y`.  If `W · y ≤ c Z · y` on `B`, the kernels agree
outside `B`, and crossing steps satisfy `M W ≤ c L Z`, then `W · y ≤ c Z · y` everywhere. -/
theorem compare_column (L Z M W : V → V → ℝ) (B : V → Prop) [DecidablePred B]
    (hL : ∀ x y, 0 ≤ L x y) (hZ : ∀ x y, 0 ≤ Z x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, L x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (hMW : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ z, M x z * W z y)
    (c : ℝ) (hc : 1 ≤ c) (y : V)
    (hin : ∀ x, B x → W x y ≤ c * Z x y)
    (hcross : ∀ x z, ¬ B x → B z → M x z * W z y ≤ c * (L x z * Z z y))
    (hout : ∀ x z, ¬ B x → ¬ B z → M x z = L x z) :
    ∀ x, W x y ≤ c * Z x y := by
  set f : V → ℝ := fun x => max (W x y - c * Z x y) 0 with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
  have hfW : ∀ x, W x y - c * Z x y ≤ f x := fun x => le_max_left _ _
  have hsum0 : ∀ x, 0 ≤ ∑ z, L x z * f z := fun x =>
    sum_nonneg fun z _ => mul_nonneg (hL x z) (hf0 z)
  have hsub : ∀ x, f x ≤ ∑ z, L x z * f z := by
    intro x
    by_cases hx : B x
    · have : W x y - c * Z x y ≤ 0 := by linarith [hin x hx]
      exact max_le (by linarith [hsum0 x]) (hsum0 x)
    · have e : W x y - c * Z x y =
          ((if x = y then 1 else 0) - c * (if x = y then 1 else 0))
            + ∑ z, (M x z * W z y - c * (L x z * Z z y)) := by
        rw [hMW x y, hLZ x y, sum_sub_distrib, ← mul_sum]
        ring
      have hd : ((if x = y then (1:ℝ) else 0) - c * (if x = y then 1 else 0)) ≤ 0 := by
        split_ifs <;> linarith
      have hterm : ∑ z, (M x z * W z y - c * (L x z * Z z y)) ≤ ∑ z, L x z * f z := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : B z
        · have h1 := hcross x z hx hz
          have h2 := mul_nonneg (hL x z) (hf0 z)
          linarith
        · rw [hout x z hx hz]
          have h3 : L x z * (W z y - c * Z z y) ≤ L x z * f z :=
            mul_le_mul_of_nonneg_left (hfW z) (hL x z)
          linarith
      exact max_le (by linarith) (hsum0 x)
  intro x
  have h := nonpos_of_le_kernel L Z hZ hZL f hsub x
  linarith [hfW x]

/-- Sensitivity under an edit inside `B`: if `W ≤ A Z` on `B × B`, the kernels agree outside
`B`, and crossing entries satisfy `M ≤ K L`, then `W ≤ K² A Z` everywhere. -/
theorem sensitivity (L Z M W : V → V → ℝ) (B : V → Prop) [DecidablePred B]
    (hL : ∀ x y, 0 ≤ L x y) (hM : ∀ x y, 0 ≤ M x y) (hZ : ∀ x y, 0 ≤ Z x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, L x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (hMW : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ z, M x z * W z y)
    (hZs : ∀ x y, Z x y = Z y x) (hWs : ∀ x y, W x y = W y x)
    (K A : ℝ) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hin : ∀ x y, B x → B y → W x y ≤ A * Z x y)
    (hcross : ∀ x z, ¬ B x → B z → M x z ≤ K * L x z)
    (hout : ∀ x z, ¬ B x → ¬ B z → M x z = L x z) :
    ∀ x y, W x y ≤ K ^ 2 * A * Z x y := by
  have hKA : 1 ≤ K * A := one_le_mul_of_one_le_of_one_le hK hA
  have hKKA : 1 ≤ K * (K * A) := one_le_mul_of_one_le_of_one_le hK hKA
  have hstep : ∀ (a : ℝ) (y : V), 0 ≤ a → ∀ x z, ¬ B x → B z → W z y ≤ a * Z z y →
      M x z * W z y ≤ (K * a) * (L x z * Z z y) := by
    intro a y ha x z hx hz hw
    calc M x z * W z y ≤ M x z * (a * Z z y) := mul_le_mul_of_nonneg_left hw (hM x z)
      _ ≤ (K * L x z) * (a * Z z y) :=
          mul_le_mul_of_nonneg_right (hcross x z hx hz) (mul_nonneg ha (hZ z y))
      _ = (K * a) * (L x z * Z z y) := by ring
  -- Step 1: sources inside the ball, factor `K A`.
  have step1 : ∀ y, B y → ∀ x, W x y ≤ (K * A) * Z x y := by
    intro y hy
    have hin1 : ∀ x, B x → W x y ≤ (K * A) * Z x y := by
      intro x hx
      have h1 := hin x y hx hy
      have h2 := mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith : (0:ℝ) ≤ A) (hZ x y))
      linarith
    exact compare_column L Z M W B hL hZ hLZ hZL hMW (K * A) hKA y hin1
      (fun x z hx hz => hstep A y (by linarith) x z hx hz (hin z y hz hy)) hout
  -- Step 2: arbitrary source, using symmetry and step 1 on `B`, factor `K (K A)`.
  intro x y
  have hin2 : ∀ x', B x' → W x' y ≤ (K * (K * A)) * Z x' y := by
    intro x' hx'
    rw [hWs x' y, hZs x' y]
    have h1 := step1 x' hx' y
    have h2 := mul_le_mul_of_nonneg_right hK
      (mul_nonneg (by linarith : (0:ℝ) ≤ K * A) (hZ y x'))
    linarith
  have hcross2 : ∀ x' z, ¬ B x' → B z →
      M x' z * W z y ≤ (K * (K * A)) * (L x' z * Z z y) := by
    intro x' z hx' hz
    refine hstep (K * A) y (by linarith) x' z hx' hz ?_
    rw [hWs z y, hZs z y]
    exact step1 z hz y
  have := compare_column L Z M W B hL hZ hLZ hZL hMW (K * (K * A)) hKKA y hin2 hcross2 hout x
  calc W x y ≤ K * (K * A) * Z x y := this
    _ = K ^ 2 * A * Z x y := by ring

/-- The constant `A` from the manuscript's entry bounds: `W ≤ 2` and `Z ≥ λ > 0` on `B`. -/
theorem inside_of_entry_bounds (Z W : V → V → ℝ) (B : V → Prop) (lam : ℝ) (hlam : 0 < lam)
    (hlow : ∀ x y, B x → B y → lam ≤ Z x y)
    (hup : ∀ x y, B x → B y → W x y ≤ 2) :
    ∀ x y, B x → B y → W x y ≤ (2 / lam) * Z x y := by
  intro x y hx hy
  have h1 := hlow x y hx hy
  have h2 : (2 / lam) * lam = 2 := by field_simp
  have h3 : (2 / lam) * lam ≤ (2 / lam) * Z x y :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [hup x y hx hy]

/-- Sensitivity with `A = 2/λ` (entries of `W` at most two, entries of `Z` on `B` at least `λ`). -/
theorem sensitivity_of_entry_bounds (L Z M W : V → V → ℝ) (B : V → Prop) [DecidablePred B]
    (hL : ∀ x y, 0 ≤ L x y) (hM : ∀ x y, 0 ≤ M x y) (hZ : ∀ x y, 0 ≤ Z x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, L x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (hMW : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ z, M x z * W z y)
    (hZs : ∀ x y, Z x y = Z y x) (hWs : ∀ x y, W x y = W y x)
    (K lam : ℝ) (hK : 1 ≤ K) (hlam : 0 < lam) (hlam2 : lam ≤ 2)
    (hlow : ∀ x y, B x → B y → lam ≤ Z x y)
    (hup : ∀ x y, B x → B y → W x y ≤ 2)
    (hcross : ∀ x z, ¬ B x → B z → M x z ≤ K * L x z)
    (hout : ∀ x z, ¬ B x → ¬ B z → M x z = L x z) :
    ∀ x y, W x y ≤ K ^ 2 * (2 / lam) * Z x y := by
  have hA : 1 ≤ 2 / lam := by rw [le_div_iff₀ hlam]; linarith
  exact sensitivity L Z M W B hL hM hZ hLZ hZL hMW hZs hWs K (2 / lam) hK hA
    (inside_of_entry_bounds Z W B lam hlam hlow hup) hcross hout

/-- Diagonal entries of a resolvent are at least one, so row sums are positive. -/
theorem rowsum_pos (L Z : V → V → ℝ) (hL : ∀ x y, 0 ≤ L x y) (hZ : ∀ x y, 0 ≤ Z x y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y) (x : V) :
    0 < ∑ y, Z x y := by
  have h1 : 1 ≤ Z x x := by
    rw [hZL x x, if_pos rfl]
    have := sum_nonneg fun w (_ : w ∈ (univ : Finset V)) => mul_nonneg (hZ x w) (hL w x)
    linarith
  have h2 : Z x x ≤ ∑ y, Z x y :=
    single_le_sum (fun y _ => hZ x y) (mem_univ x)
  linarith

/-- Two-sided entrywise comparison transfers to normalised rows `m^x_z = Z x z / ∑_y Z x y`. -/
theorem normalized_compare (Z W : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (c c' : ℝ) (hc : 0 ≤ c)
    (hup : ∀ x y, W x y ≤ c * Z x y) (hdn : ∀ x y, Z x y ≤ c' * W x y)
    (hSZ : ∀ x, 0 < ∑ y, Z x y) (hSW : ∀ x, 0 < ∑ y, W x y) :
    ∀ x z, W x z / ∑ y, W x y ≤ c * c' * (Z x z / ∑ y, Z x y) := by
  intro x z
  have hsum : ∑ y, Z x y ≤ c' * ∑ y, W x y := by
    rw [mul_sum]; exact sum_le_sum fun y _ => hdn x y
  rw [div_le_iff₀ (hSW x)]
  have e : c * c' * (Z x z / ∑ y, Z x y) * ∑ y, W x y
      = (c * Z x z) * (c' * ∑ y, W x y) / ∑ y, Z x y := by ring
  rw [e, le_div_iff₀ (hSZ x)]
  calc W x z * ∑ y, Z x y ≤ (c * Z x z) * ∑ y, Z x y :=
        mul_le_mul_of_nonneg_right (hup x z) (hSZ x).le
    _ ≤ (c * Z x z) * (c' * ∑ y, W x y) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hc (hZ x z))

/-- Edit inside a ball, both directions: normalised rows change by at most the product of
the two sensitivity factors, in either direction. -/
theorem edit_ratio (L Z M W : V → V → ℝ) (B : V → Prop) [DecidablePred B]
    (hL : ∀ x y, 0 ≤ L x y) (hM : ∀ x y, 0 ≤ M x y)
    (hZ : ∀ x y, 0 ≤ Z x y) (hW : ∀ x y, 0 ≤ W x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, L x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (hMW : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ z, M x z * W z y)
    (hWM : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ w, W x w * M w y)
    (hZs : ∀ x y, Z x y = Z y x) (hWs : ∀ x y, W x y = W y x)
    (K A K' A' : ℝ) (hK : 1 ≤ K) (hA : 1 ≤ A) (hK' : 1 ≤ K') (hA' : 1 ≤ A')
    (hin : ∀ x y, B x → B y → W x y ≤ A * Z x y)
    (hin' : ∀ x y, B x → B y → Z x y ≤ A' * W x y)
    (hcross : ∀ x z, ¬ B x → B z → M x z ≤ K * L x z)
    (hcross' : ∀ x z, ¬ B x → B z → L x z ≤ K' * M x z)
    (hout : ∀ x z, ¬ B x → ¬ B z → M x z = L x z) :
    ∀ x z,
      W x z / ∑ y, W x y ≤ (K ^ 2 * A) * (K' ^ 2 * A') * (Z x z / ∑ y, Z x y) ∧
      Z x z / ∑ y, Z x y ≤ (K' ^ 2 * A') * (K ^ 2 * A) * (W x z / ∑ y, W x y) := by
  have up := sensitivity L Z M W B hL hM hZ hLZ hZL hMW hZs hWs K A hK hA hin hcross hout
  have dn := sensitivity M W L Z B hM hL hW hMW hWM hLZ hWs hZs K' A' hK' hA' hin' hcross'
    (fun x z hx hz => (hout x z hx hz).symm)
  have hSZ := rowsum_pos L Z hL hZ hZL
  have hSW := rowsum_pos M W hM hW hWM
  have hc : 0 ≤ K ^ 2 * A := by positivity
  have hc' : 0 ≤ K' ^ 2 * A' := by positivity
  intro x z
  exact ⟨normalized_compare Z W hZ _ _ hc up dn hSZ hSW x z,
    normalized_compare W Z hW _ _ hc' dn up hSW hSZ x z⟩

/-- Row mass bound `(eq:mass)`: rows leak at most `ε` out of `T`, rows of `T \ P` send at
least `8`.  Then for `x ∈ T` the mass of row `x` of `Z` on `P` is at least `(1 - ε - 1/8)`
times the full row sum. -/
theorem mass_bound (L Z : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (hL : ∀ x y, 0 ≤ L x y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (T P : V → Prop) [DecidablePred T] [DecidablePred P]
    (hPT : ∀ z, P z → T z) (ε : ℝ)
    (hleak : ∀ w, ∑ z ∈ univ.filter (fun z => ¬ T z), L w z ≤ ε)
    (hsend : ∀ z, T z → ¬ P z → 8 ≤ ∑ y, L z y)
    (x : V) (hx : T x) :
    (1 - ε - 1 / 8) * ∑ y, Z x y ≤ ∑ z ∈ univ.filter P, Z x z := by
  set S := ∑ y, Z x y with hSdef
  have hS : 0 ≤ S := sum_nonneg fun y _ => hZ x y
  -- the part outside `T` (no identity contribution since `x ∈ T`)
  have hleakZ : ∑ z, (if ¬ T z then Z x z else 0) ≤ ε * S := by
    calc ∑ z, (if ¬ T z then Z x z else 0)
        = ∑ z, ∑ w, Z x w * (if ¬ T z then L w z else 0) := by
          refine sum_congr rfl fun z _ => ?_
          by_cases hz : T z
          · simp [hz]
          · have hxz : x ≠ z := fun h => hz (h ▸ hx)
            rw [if_pos hz, hZL x z, if_neg hxz, zero_add]
            refine sum_congr rfl fun w _ => ?_
            rw [if_pos hz]
      _ = ∑ w, Z x w * ∑ z, (if ¬ T z then L w z else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [mul_sum]
      _ ≤ ∑ w, Z x w * ε := by
          refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hZ x w)
          have := hleak w
          rwa [sum_filter] at this
      _ = ε * S := by rw [← sum_mul, mul_comm]
  -- the part in `T \ P`
  have hmid : 8 * ∑ z, (if T z ∧ ¬ P z then Z x z else 0) ≤ S := by
    calc 8 * ∑ z, (if T z ∧ ¬ P z then Z x z else 0)
        = ∑ z, 8 * (if T z ∧ ¬ P z then Z x z else 0) := by rw [mul_sum]
      _ ≤ ∑ z, Z x z * ∑ y, L z y := by
          refine sum_le_sum fun z _ => ?_
          split_ifs with h
          · have h1 := mul_le_mul_of_nonneg_left (hsend z h.1 h.2) (hZ x z)
            linarith
          · rw [mul_zero]
            exact mul_nonneg (hZ x z) (sum_nonneg fun y _ => hL z y)
      _ = ∑ y, ∑ z, Z x z * L z y := by
          simp_rw [mul_sum]
          rw [sum_comm]
      _ = ∑ y, (Z x y - (if x = y then 1 else 0)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [hZL x y]
          ring
      _ = S - 1 := by
          rw [sum_sub_distrib, hSdef]
          simp
      _ ≤ S := by linarith
  have hsplit : S = ∑ z, (if P z then Z x z else 0)
      + ∑ z, (if T z ∧ ¬ P z then Z x z else 0) + ∑ z, (if ¬ T z then Z x z else 0) := by
    rw [hSdef, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : P z
    · simp [hp, hPT z hp]
    · by_cases ht : T z <;> simp [hp, ht]
  rw [sum_filter]
  linarith

/-- Normalised form of `(eq:mass)`: `∑_{z ∈ P} m^x_z ≥ 1 - ε - 1/8` for `x ∈ T`. -/
theorem mass_bound_normalized (L Z : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (hL : ∀ x y, 0 ≤ L x y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y)
    (T P : V → Prop) [DecidablePred T] [DecidablePred P]
    (hPT : ∀ z, P z → T z) (ε : ℝ)
    (hleak : ∀ w, ∑ z ∈ univ.filter (fun z => ¬ T z), L w z ≤ ε)
    (hsend : ∀ z, T z → ¬ P z → 8 ≤ ∑ y, L z y)
    (x : V) (hx : T x) :
    1 - ε - 1 / 8 ≤ ∑ z ∈ univ.filter P, Z x z / ∑ y, Z x y := by
  have hpos := rowsum_pos L Z hL hZ hZL x
  rw [← sum_div, le_div_iff₀ hpos]
  exact mass_bound L Z hZ hL hZL T P hPT ε hleak hsend x hx

end Green44

#print axioms Green44.nonpos_of_le_kernel
#print axioms Green44.compare_column
#print axioms Green44.sensitivity
#print axioms Green44.sensitivity_of_entry_bounds
#print axioms Green44.normalized_compare
#print axioms Green44.edit_ratio
#print axioms Green44.mass_bound
#print axioms Green44.mass_bound_normalized
