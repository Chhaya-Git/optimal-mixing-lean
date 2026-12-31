module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Real
noncomputable section
namespace Flags
def plog (a : ℝ) := a * log a
def phi (a : ℝ) := plog a - a + 1

lemma phi_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ phi a := by
  rcases ha.eq_or_lt with rfl | h
  · simp [phi, plog]
  have hx := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) ha
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h.ne'] at hx
  unfold phi plog
  linarith

lemma phi_upper {a : ℝ} (ha : 0 ≤ a) : phi a ≤ (a-1)^2 := by
  rcases ha.eq_or_lt with rfl | h
  · simp [phi, plog]
  unfold phi plog
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) ha]

lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    phi a - phi b ≤ (a-b) * log a := by
  rcases hb.eq_or_lt with rfl | h
  · unfold phi plog
    linarith
  have hx := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ha h)) hb
  rw [Real.log_div ha.ne' h.ne', mul_sub b (a/b), mul_div_cancel₀ _ h.ne'] at hx
  unfold phi plog
  linarith only [hx]

lemma diff_phi (t α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    phi ((1+t)^2) - phi (1+2*α*t+t^2) ≤ 4*t^2 := by
  have hb : 0 ≤ 1+2*α*t+t^2 := by
    nlinarith only [sq_nonneg (α+t), mul_nonneg (sub_nonneg.mpr h1) (add_nonneg zero_le_one h0)]
  by_cases hp : 0 ≤ t
  · have ht : 0 < 1 + t := by linarith
    have hp1 : 1 ≤ (1+t)^2 := by nlinarith
    apply le_trans (tangent (sq_pos_of_pos ht) hb)
    have hx : (1+t)^2 - (1+2*α*t+t^2) ≤ 2*t := by nlinarith
    apply le_trans (mul_le_mul_of_nonneg_right hx (Real.log_nonneg hp1))
    rw [Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) hp]
  by_cases hn : t ≤ -2
  · have h : 1 ≤ (1+t)^2 := by
      linarith only [mul_nonneg_of_nonpos_of_nonpos
        (show t ≤ 0 by linarith) (show t+2 ≤ 0 by linarith)]
    apply le_trans (tangent (lt_of_lt_of_le zero_lt_one h) hb)
    have hd : (1+t)^2 - (1+2*α*t+t^2) ≤ 0 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (le_of_not_ge hp)]
    exact (mul_nonpos_of_nonpos_of_nonneg hd (Real.log_nonneg h)).trans (by positivity)
  have ht : (2+t)^2 ≤ 4 := by nlinarith
  have hi : ((1+t)^2-1)^2 = (2+t)^2 * t^2 := by ring
  linarith only [hi, phi_nonneg hb, phi_upper (sq_nonneg (1+t)),
    mul_le_mul_of_nonneg_right ht (sq_nonneg t)]

lemma scale_plog {x y : ℝ} : plog (x*y) = y * plog x + x * plog y := by
  by_cases hx : x = 0
  · simp [hx, plog]
  by_cases hy : y = 0
  · simp [hy, plog]
  unfold plog
  rw [Real.log_mul hx hy]
  ring

lemma one_atom (u g α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    plog ((u+g)^2) - plog (u^2+2*α*u*g+g^2)
    ≤ 2*(1-α)*u*(log (u^2)+1)*g + 4*g^2 := by
  by_cases hu : u = 0
  · simp only [hu, zero_add, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
       zero_pow, sub_self]
    positivity
  have hd := mul_le_mul_of_nonneg_left (diff_phi (g/u) α h0 h1) (sq_nonneg u)
  have heq₁ : (u+g)^2 = u^2 * (1+g/u)^2 := by field_simp
  have heq₂ : u^2+2*α*u*g+g^2 = u^2*(1+2*α*(g/u)+(g/u)^2) := by field_simp
  rw [show u^2 * (4*(g/u)^2) = 4*g^2 by field_simp] at hd
  have hdiff : u^2 * ((1+g/u)^2 - (1+2*α*(g/u)+(g/u)^2)) = 2*(1-α)*u*g := by
    field_simp
    ring
  rw [heq₁, heq₂, scale_plog, scale_plog]
  unfold phi at hd
  rw [show plog (u^2) = u^2*log (u^2) from rfl]
  linarith only [hd, hdiff, congrArg (log (u^2) * ·) hdiff]


lemma young_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    x * log y ≤ plog x + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [plog] using hy
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (hs hx) hx)) hx.le
  rw [Real.log_div (hs hx).ne' hx.ne', mul_sub x (y/x), mul_div_cancel₀ _ hx.ne'] at ht
  unfold plog
  linarith

variable {I : Type*} [Fintype I]

def tot (p X : I → ℝ) := ∑ i, p i * X i
def ent (p X : I → ℝ) := (∑ i, p i * plog (X i)) - plog (tot p X)

lemma tot_pos {p X : I → ℝ} (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ X i)
    (i : I) (hi : 0 < X i) : 0 < tot p X :=
  Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hx j))
    ⟨i, Finset.mem_univ _, mul_pos (hp _) hi⟩

lemma ent_dual {p X h : I → ℝ} (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ X i) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ i, 0 < X i → 0 < h i) (ht : tot p h ≤ 1) :
    (∑ i, p i * (X i * log (h i))) ≤ ent p X := by
  have ht0 : 0 ≤ tot p X := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)
  have main : (∑ i, p i * (X i * log (h i))) +
      tot p X * log (tot p X) ≤
      (∑ i, p i * plog (X i)) + tot p X * tot p h - tot p X := by
    have h' (i : I) : X i * log (h i) + X i * log (tot p X) ≤
        plog (X i) + tot p X * h i - X i := by
      rcases (hx i).eq_or_lt with he | hi
      · rw [← he]
        simpa [plog] using mul_nonneg ht0 (hh i)
      have hy := tot_pos hp hx i hi
      have hh' := hs i hi
      have ht' := young_log (hx i) (mul_nonneg ht0 (hh i))
        (fun _ => mul_pos hy hh')
      rw [Real.log_mul hy.ne' hh'.ne'] at ht'
      linarith
    let t := tot p X
    change _ + (∑ i, p i * X i) * log t ≤
      _ + t * (∑ i, p i * h i) - (∑ i, p i * X i)
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [t]
    linarith only [mul_le_mul_of_nonneg_left (h' i) (hp i).le]
  unfold ent
  rw [show plog (tot p X) = tot p X * log (tot p X) from rfl]
  linarith only [main, mul_le_mul_of_nonneg_left ht ht0]


lemma ent_eq_dual {p X : I → ℝ} (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ X i) :
    ent p X = ∑ i, p i * (X i * log (X i / tot p X)) := by
  unfold ent
  let t := tot p X
  change _ - (∑ i, p i * X i) * log t = _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hx i).eq_or_lt with he | hi
  · simp [← he, plog]
  rw [Real.log_div hi.ne' (tot_pos hp hx i hi).ne']
  unfold plog
  dsimp [t]
  ring

theorem ent_subadd {p X Y : I → ℝ} (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    ent p (fun i => X i + Y i) ≤ ent p X + ent p Y := by
  let Z := fun i => X i + Y i
  have hz : ∀ i, 0 ≤ Z i := fun i => add_nonneg (hx i) (hy i)
  let h := fun i => Z i / tot p Z
  have ht0 : 0 ≤ tot p Z := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hz i)
  have hh : ∀ i, 0 ≤ h i := fun i => div_nonneg (hz i) ht0
  have hpos (i : I) (hi : 0 < Z i) : 0 < h i := div_pos hi (tot_pos hp hz i hi)
  have ht : tot p h ≤ 1 := by
    have hid : tot p h = tot p Z / tot p Z := by
      change (∑ i, p i * (Z i / tot p Z)) = (∑ i, p i * Z i) / tot p Z
      simp_rw [← mul_div_assoc]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hid]
    by_cases hn : tot p Z = 0
    · simp [hn]
    exact (div_self hn).le
  have ha := ent_dual hp hx hh (fun i hi => hpos i (add_pos_of_pos_of_nonneg hi (hy i))) ht
  have hb := ent_dual hp hy hh (fun i hi => hpos i (add_pos_of_nonneg_of_pos (hx i) hi)) ht
  refine le_trans ?_ (add_le_add ha hb)
  rw [ent_eq_dual hp hz, ← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    change p i * ((X i + Y i) * log (h i)) = _
    ring)


/-- Splitting a signed input u+g on all conditional fibres. Centring says
    that the integral of the fluctuation times any function of the exterior
    parameters is zero. The output deviation coefficients are α and β. -/
theorem entropy_split {p u g α β : I → ℝ} (hp : ∀ i, 0 < p i)
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1)
    (hab : ∀ i, α i ^ 2 + β i ^ 2 = 1)
    (hcent : ∀ k : ℝ → ℝ → ℝ, (∑ i, p i * (k (u i) (α i) * g i)) = 0) :
    ent p (fun i => (u i + g i)^2) ≤
    ent p (fun i => (u i + α i*g i)^2) +
    ent p (fun i => (β i*g i)^2) + 4 * tot p (fun i => (g i)^2) := by
  let f := fun i => (u i + g i)^2
  let z := fun i => (u i + α i*g i)^2 + (β i*g i)^2
  have hz (i) : z i = u i ^ 2 + 2*α i*u i*g i + g i ^ 2 := by
    dsimp [z]
    linarith only [congrArg (g i ^ 2 * ·) (hab i)]
  have hm : tot p f = tot p z := by
    apply sub_eq_zero.mp
    rw [← hcent (fun v a => 2*(1-a)*v)]
    unfold tot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    unfold f
    ring
  have hs : ent p f ≤ ent p z + 4 * tot p (fun i => g i ^ 2) := by
    unfold ent
    rw [hm]
    have hineq : (∑ i, p i * plog (f i)) - (∑ i, p i * plog (z i)) ≤
        0 + 4 * tot p (fun i => g i ^ 2) := by
      rw [← hcent (fun v a => 2*(1-a)*v*(log (v^2)+1))]
      unfold tot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hz]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left
        (one_atom (u i) (g i) (α i) (h0 i) (h1 i)) (hp i).le]
    linarith only [hineq]
  exact hs.trans (add_le_add_left (ent_subadd hp
    (fun i => sq_nonneg (u i+α i*g i)) (fun i => sq_nonneg (β i*g i))) _)

#print axioms diff_phi
#print axioms ent_subadd
#print axioms entropy_split
end Flags
