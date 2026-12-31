module
public import Centre45

@[expose] public section

/-! Comparison of normalised Green rows for the kernels `Lw N T` and `Lw N U` that differ
only on the set `B`, via `Green44.edit_ratio` with `K = K' = d^3`, `A = A' = d^169`. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind)
open PaperB Independent44 Marked44 Root44 Clipped44
set_option linter.unusedSectionVars false

namespace Compare45

variable {V : Type*} [Fintype V]

/-- With `β = (d^3)⁻¹`, changing the target set at one endpoint changes a weight by at most
`d^3`. -/
lemma tw_le (T U : V → Prop) {d : ℝ} (hd : 2 ≤ d) (v : V) :
    Boundary44.tw U ((d^3)⁻¹) v ≤ d^3 * Boundary44.tw T ((d^3)⁻¹) v := by
  have h3 : 0 < d^3 := by positivity
  have h1 : 1 ≤ d^3 := one_le_pow₀ (by linarith)
  have hU : Boundary44.tw U ((d^3)⁻¹) v ≤ 1 := by
    unfold Boundary44.tw; split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ h1
  have hT : 1 ≤ d^3 * Boundary44.tw T ((d^3)⁻¹) v := by
    unfold Boundary44.tw; split_ifs
    · linarith
    · rw [mul_inv_cancel₀ h3.ne']
  linarith

lemma Lw_cross (N : V → Finset V) (T U : V → Prop) {d D : ℝ} (hd : 2 ≤ d) (hD : 0 < D)
    (x z : V) (hx : Boundary44.tw U ((d^3)⁻¹) x = Boundary44.tw T ((d^3)⁻¹) x) :
    Boundary44.Lw N U D ((d^3)⁻¹) x z ≤ d^3 * Boundary44.Lw N T D ((d^3)⁻¹) x z := by
  have hβ : (0:ℝ) ≤ (d^3)⁻¹ := by positivity
  unfold Boundary44.Lw
  rw [hx]
  have ha : 0 ≤ 8 / D * Boundary44.tw T ((d^3)⁻¹) x :=
    mul_nonneg (by positivity) (Boundary44.tw_nonneg T hβ x)
  have hc : (0:ℝ) ≤ if z ∈ N x then 1 else 0 := by split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tw_le T U hd z) ha) hc
  calc 8 / D * (Boundary44.tw T ((d^3)⁻¹) x * Boundary44.tw U ((d^3)⁻¹) z) *
        (if z ∈ N x then 1 else 0)
      = 8 / D * Boundary44.tw T ((d^3)⁻¹) x * Boundary44.tw U ((d^3)⁻¹) z *
        (if z ∈ N x then 1 else 0) := by ring
    _ ≤ 8 / D * Boundary44.tw T ((d^3)⁻¹) x * (d^3 * Boundary44.tw T ((d^3)⁻¹) z) *
        (if z ∈ N x then 1 else 0) := this
    _ = d^3 * (8 / D * (Boundary44.tw T ((d^3)⁻¹) x * Boundary44.tw T ((d^3)⁻¹) z) *
        (if z ∈ N x then 1 else 0)) := by ring

lemma tw_eq (T U B : V → Prop) (β : ℝ) (hTU : ∀ y, ¬ B y → (T y ↔ U y)) (v : V)
    (hv : ¬ B v) : Boundary44.tw U β v = Boundary44.tw T β v := by
  unfold Boundary44.tw
  rw [propext (hTU v hv)]

/-- Inner comparison on `B × B`: `2 ≤ d · d^168 · (d^168)⁻¹ ≤ d^169 · (d^168)⁻¹`. -/
lemma inner (d : ℝ) (hd : 2 ≤ d) (a b : ℝ) (ha : a ≤ 2) (hb : (d^168)⁻¹ ≤ b) :
    a ≤ d^169 * b := by
  have h0 : 0 < d^168 := by positivity
  have : d ≤ d^169 * (d^168)⁻¹ := by
    rw [pow_succ, mul_comm (d^168) d, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
  have h2 : d^169 * (d^168)⁻¹ ≤ d^169 * b :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  linarith

theorem compare (N : V → Finset V) (T U B : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D)
    (hTU : ∀ y, ¬ B y → (T y ↔ U y)) (Z W : V → V → ℝ)
    (hZ : ∀ x y, 0 ≤ Z x y) (hW : ∀ x y, 0 ≤ W x y)
    (hz : ∀ x y, Z x y ≤ 2) (hw : ∀ x y, W x y ≤ 2)
    (hzB : ∀ x y, B x → B y → (d^168)⁻¹ ≤ Z x y)
    (hwB : ∀ x y, B x → B y → (d^168)⁻¹ ≤ W x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, Boundary44.Lw N T D ((d^3)⁻¹) x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * Boundary44.Lw N T D ((d^3)⁻¹) w y)
    (hMW : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ z, Boundary44.Lw N U D ((d^3)⁻¹) x z * W z y)
    (hWM : ∀ x y, W x y = (if x = y then 1 else 0) + ∑ w, W x w * Boundary44.Lw N U D ((d^3)⁻¹) w y)
    (hZs : ∀ x y, Z x y = Z y x) (hWs : ∀ x y, W x y = W y x) (x z : V) :
    W x z / ∑ y, W x y ≤ d ^ 350 * (Z x z / ∑ y, Z x y) := by
  have hβ : (0:ℝ) ≤ (d^3)⁻¹ := by positivity
  have h1 : (1:ℝ) ≤ d := by linarith
  have hK : (1:ℝ) ≤ d^3 := one_le_pow₀ h1
  have hA : (1:ℝ) ≤ d^169 := one_le_pow₀ h1
  have key := Green44.edit_ratio (Boundary44.Lw N T D ((d^3)⁻¹)) Z
    (Boundary44.Lw N U D ((d^3)⁻¹)) W B
    (Boundary44.Lw_nonneg N T hD.le hβ) (Boundary44.Lw_nonneg N U hD.le hβ)
    hZ hW hLZ hZL hMW hWM hZs hWs (d^3) (d^169) (d^3) (d^169) hK hA hK hA
    (fun x y hx hy => inner d hd _ _ (hw x y) (hzB x y hx hy))
    (fun x y hx hy => inner d hd _ _ (hz x y) (hwB x y hx hy))
    (fun x z hx _ => Lw_cross N T U hd hD x z (tw_eq T U B _ hTU x hx))
    (fun x z hx _ => Lw_cross N U T hd hD x z (tw_eq T U B _ hTU x hx).symm)
    (fun x z hx hz => by
      unfold Boundary44.Lw
      rw [tw_eq T U B _ hTU x hx, tw_eq T U B _ hTU z hz])
    x z
  have hpow : (d^3)^2 * d^169 * ((d^3)^2 * d^169) = d^350 := by ring
  rw [hpow] at key
  exact key.1

end Compare45

#print axioms Compare45.compare
