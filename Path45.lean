module
public import Locality45

@[expose] public section

open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)

namespace Path45
open Locality45
variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem edge (G : Network V) (T : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D) (hDd : D ≤ d)
    (x v : V) (hv : v ∈ G.nb x) : (d^7)⁻¹ ≤ Boundary44.Lw G.nb T D ((d^3)⁻¹) x v := by
  have hd0 : 0 < d := by linarith
  have hβ0 : 0 < (d^3)⁻¹ := by positivity
  have hβ1 : (d^3)⁻¹ ≤ (1:ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have htw : ∀ w, (d^3)⁻¹ ≤ Boundary44.tw T ((d^3)⁻¹) w := by
    intro w; unfold Boundary44.tw; split_ifs <;> linarith
  have h8 : (d)⁻¹ ≤ 8 / D := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd0 hD]; linarith
  have hp : (d^3)⁻¹ * (d^3)⁻¹ ≤ Boundary44.tw T ((d^3)⁻¹) x * Boundary44.tw T ((d^3)⁻¹) v :=
    mul_le_mul (htw x) (htw v) hβ0.le (by linarith [htw x])
  unfold Boundary44.Lw
  rw [ite_eq_left hv, mul_one]
  calc (d^7)⁻¹ = d⁻¹ * ((d^3)⁻¹ * (d^3)⁻¹) := by
        rw [← mul_inv, ← mul_inv]; ring_nf
    _ ≤ _ := mul_le_mul h8 hp (by positivity) (by positivity)

theorem lower (G : Network V) (T : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D) (hDd : D ≤ d)
    (Z : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (hLZ : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, Boundary44.Lw G.nb T D ((d^3)⁻¹) x z * Z z y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * Boundary44.Lw G.nb T D ((d^3)⁻¹) w y)
    (u x y : V) (hx : reach G 8 u x) (hy : reach G 8 u y) : (d^168)⁻¹ ≤ Z x y := by
  set L := Boundary44.Lw G.nb T D ((d^3)⁻¹)
  set c : ℝ := (d^7)⁻¹ with hc
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hβ : (0:ℝ) ≤ (d^3)⁻¹ := by positivity
  have hL0 : ∀ a b, 0 ≤ L a b := fun a b => Boundary44.Lw_nonneg G.nb T hD.le hβ a b
  have hind : ∀ p : Prop, (0:ℝ) ≤ if p then 1 else 0 := fun p => by split_ifs <;> norm_num
  -- left propagation
  have left : ∀ (b : V) (n : ℕ) (a : V), reach G n u a → c^n * Z u b ≤ Z a b := by
    intro b n
    induction n with
    | zero => intro a ha; rw [(reach_zero G u a).mp ha]; simp
    | succ n ih =>
      intro a ha
      rcases (reach_succ G n u a).mp ha with h | ⟨v, hv, h⟩
      · calc c^(n+1) * Z u b ≤ c^n * Z u b :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 (by omega)) (hZ _ _)
          _ ≤ Z a b := ih a h
      · have hs : L a v * Z v b ≤ ∑ z, L a z * Z z b :=
          Finset.single_le_sum (f := fun z => L a z * Z z b)
            (fun z _ => mul_nonneg (hL0 a z) (hZ z b)) (Finset.mem_univ v)
        have he : c ≤ L a v := edge G T d D hd hD hDd a v hv
        calc c^(n+1) * Z u b = c * (c^n * Z u b) := by ring
          _ ≤ L a v * Z v b := mul_le_mul he (ih v h) (mul_nonneg (pow_nonneg hc0 _) (hZ _ _)) (hL0 a v)
          _ ≤ Z a b := by rw [hLZ a b]; linarith [hind (a = b)]
  -- right propagation
  have right : ∀ (n : ℕ) (b : V), reach G n u b → c^n * Z u u ≤ Z u b := by
    intro n
    induction n with
    | zero => intro b hb; rw [← (reach_zero G u b).mp hb]; simp
    | succ n ih =>
      intro b hb
      rcases (reach_succ G n u b).mp hb with h | ⟨v, hv, h⟩
      · calc c^(n+1) * Z u u ≤ c^n * Z u u :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 (by omega)) (hZ _ _)
          _ ≤ Z u b := ih b h
      · have hs : Z u v * L v b ≤ ∑ w, Z u w * L w b :=
          Finset.single_le_sum (f := fun w => Z u w * L w b)
            (fun w _ => mul_nonneg (hZ u w) (hL0 w b)) (Finset.mem_univ v)
        have he : c ≤ L v b := edge G T d D hd hD hDd v b ((G.sym b v).mp hv)
        calc c^(n+1) * Z u u = (c^n * Z u u) * c := by ring
          _ ≤ Z u v * L v b := mul_le_mul (ih v h) he hc0 (hZ u v)
          _ ≤ Z u b := by rw [hZL u b]; linarith [hind (u = b)]
  have huu : 1 ≤ Z u u := by
    rw [hLZ u u, ite_eq_left rfl]
    linarith [Finset.sum_nonneg (fun z (_ : z ∈ (univ : Finset V)) => mul_nonneg (hL0 u z) (hZ z u))]
  have h1 := left y 8 x hx
  have h2 := right 8 y hy
  have hc8 : 0 ≤ c^8 := by positivity
  have key : c^8 * c^8 ≤ Z x y := by
    calc c^8 * c^8 ≤ c^8 * (c^8 * Z u u) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hc8
      _ ≤ c^8 * Z u y := mul_le_mul_of_nonneg_left h2 hc8
      _ ≤ Z x y := h1
  have hfin : (d^168)⁻¹ ≤ c^8 * c^8 := by
    rw [hc, inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  linarith

end Path45

#print axioms Path45.edge
#print axioms Path45.lower
