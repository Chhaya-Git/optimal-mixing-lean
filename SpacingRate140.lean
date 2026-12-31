module
public import Draw84

@[expose] public section

/- Joint source Rate84.lean from lean84, renaming local imports for the combined replay. -/
noncomputable section
namespace PaperB.Draw84
open Real

private lemma log_ratio_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ x / y - 1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

private lemma log_edge_lower {k : ℝ} (hk : 0 < k) :
    -(1 / k) ≤ log (1 - 1 / (k+1)) := by
  have h : 0 < 1 - 1 / (k+1) :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < k+1)).mpr (by linarith))
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr h)
  have hid : (1 - 1 / (k+1))⁻¹ - 1 = 1 / k := by
    have haux : 1 - 1/(k+1) = k/(k+1) := by field_simp; ring
    rw [haux, inv_div]
    field_simp
    ring
  rw [log_inv, hid] at hlog
  linarith

private lemma log_edge_step {q : ℝ} (hq : 1 < q) :
    log (1 - 1 / (q+1)) - log (1 - 1 / q) ≤ 1 / (q^2 - 1) := by
  have hq0 : 0 < q := by linarith
  have h : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq)
  have hs : 0 < 1 - 1 / (q+1) :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < q+1)).mpr (by linarith))
  have hl : 0 < q^2 - 1 := by nlinarith
  have hq1 : 0 < q - 1 := by linarith
  apply (log_ratio_bound hs h).trans_eq
  field_simp
  ring

private lemma log_power_ratio {x y a q : ℝ} {d : ℕ}
    (hq : 1 < q) (ha : a ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hp : x ≤ (1-a/q)^d * y) :
    log x - log y ≤ -(d:ℝ) * a / q := by
  have hq0 : 0 < q := by linarith
  have h : 0 < 1-a/q := sub_pos.mpr ((div_lt_one hq0).mpr (ha.trans_lt hq))
  have hl := log_le_log (div_pos hx hy) ((div_le_iff₀ hy).mpr hp)
  rw [log_div hx.ne' hy.ne', log_pow] at hl
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h)
    (Nat.cast_nonneg (α := ℝ) d)
  linear_combination hl + hb

/-- A comparison of coverage probabilities gives a lower bound
on the increment in the rate when one draw is added. -/
theorem rate_degree_lower {d k : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < p d k) (hpos' : 0 < p (d+1) k)
    (hp : p d k ≤ (1 - (1 - 1 / (k : ℝ))^d) * p (d+1) k) :
    (1 - 1 / (k : ℝ))^d - 1 / (2 * (k : ℝ)) ≤
      rate (d+1) (k+1) - rate d (k+1) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := (log_ratio_bound hpos hpos').trans
      (sub_le_sub_right ((div_le_iff₀ hpos').mpr hp) 1)
  unfold rate
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination hl + log_edge_lower hk0 / 2

/-- The comparison with one more required name bounds the rate
increment when one colour is added. -/
theorem rate_palette_upper {d k : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < p d k) (hpos' : 0 < p d (k+1))
    (hp : p d (k+1) ≤ (1 - (1 - 1 / (k : ℝ))^d / (k+1))^d * p d k) :
    rate d (k+1+1) - rate d (k+1) ≤
      1 / ((k : ℝ)+1) + (d : ℝ) / (2 * (((k : ℝ)+1)^2 - 1)) -
         (d : ℝ) * (1 - 1 / (k : ℝ))^d / (k+1) := by
  have hk1 : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hq : 1 < (k : ℝ) + 1 := by linarith
  have hq0 : 0 < (k : ℝ) + 1 := by positivity
  have ha : (1 - 1 / (k : ℝ))^d ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr ((div_le_one hk0).mpr hk1.le)) (by simp)
  have hcov := log_power_ratio hq ha hpos' hpos hp
  have hnames : log ((k : ℝ)+1+1) - log (k+1) ≤ 1 / (k+1) := by
    apply (log_ratio_bound (by positivity) hq0).trans_eq
    field_simp
    ring
  have hedge := mul_le_mul_of_nonneg_left (log_edge_step hq) (Nat.cast_nonneg (α := ℝ) d)
  unfold rate
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← div_div (d:ℝ) 2]
  linear_combination hcov + hnames + hedge / 2

private lemma degree_strict {a k : ℝ} (hk : 0 < k) (ha : 4 ≤ k * a) :
    3 / k < a - 1 / (2*k) := by
  field_simp
  linarith

/-- If the expected number of missing names is at least four, a single
additional draw gains more than twice the reciprocal palette size. -/
theorem rate_degree_gt {d k : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < p d k) (hpos' : 0 < p (d+1) k)
    (hp : p d k ≤ (1 - (1 - 1 / (k : ℝ))^d) * p (d+1) k)
    (ha : 4 ≤ (k : ℝ) * (1 - 1 / (k : ℝ))^d) :
    2 / ((k : ℝ)+1) < rate (d+1) (k+1) - rate d (k+1) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply lt_of_lt_of_le _ (rate_degree_lower hk hpos hpos' hp)
  apply lt_trans _ (degree_strict hk0 ha)
  apply (div_lt_div_iff₀ (by positivity) hk0).mpr
  linarith

/-- For at least as many draws as colours, one extra colour loses
more than twice the reciprocal of the original palette size. -/
theorem rate_palette_lt {d k : ℕ} (hk : 2 ≤ k)
    (hpos : 0 < p d k) (hpos' : 0 < p d (k+1))
    (hp : p d (k+1) ≤ (1 - (1 - 1 / (k : ℝ))^d / (k+1))^d * p d k)
    (ha : 4 ≤ (k : ℝ) * (1 - 1 / (k : ℝ))^d) (hd : k+1 ≤ d) :
    rate d (k+1+1) - rate d (k+1) < -2 / ((k : ℝ)+1) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdk : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have hd0 : 0 < (d : ℝ) := hk0.trans_le hdk
  have hb := lt_of_le_of_lt (div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ 3) hk0 hdk) (degree_strict hk0 ha)
  have hc := (div_lt_iff₀ hd0).mp hb
  have hedge : (d : ℝ) / (2 * (((k : ℝ)+1)^2 - 1)) ≤
      (d : ℝ) / (2 * (k : ℝ) * (k+1)) :=
    div_le_div_of_nonneg_left hd0.le (by positivity) (by nlinarith)
  apply lt_of_le_of_lt (rate_palette_upper hk hpos hpos' hp)
  refine lt_of_le_of_lt (sub_le_sub_right (add_le_add_right hedge _) _) ?_
  rw [show 1 / ((k : ℝ)+1) + (d : ℝ) / (2 * (k : ℝ) * (k+1)) -
         (d : ℝ) * (1 - 1 / (k : ℝ))^d / (k+1) =
      (1 - (d : ℝ) * ((1 - 1 / (k : ℝ))^d - 1 / (2*k))) / (k+1) by rw [← div_div (d:ℝ) (2*k)]; ring]
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  linarith

end PaperB.Draw84
#print axioms PaperB.Draw84.rate_palette_lt
