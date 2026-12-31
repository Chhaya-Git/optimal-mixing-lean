module
public import BaselineAxis113

@[expose] public section

/-! The signed baseline is D times a covariance. We centre both axes
at the common exponential for a perfectly uniform marginal. The error
on omitted names is their total probability times that centre squared. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1700000
variable {q D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ}

theorem Scale.axis_err113 (H : Scale D q ℓ r) {p : Fin q → ℝ}
    (hp : Law p) (a : Fin q) (ha : p a = 0) :
    err111 p (axis113 D (retained112 a p) p) (exp (-(D:ℝ)/((q:ℝ)-1))) ≤
      ((72*(lineFactor111 q ℓ)^2 + 36*(lineFactor111 q ℓ)^2/(tol q)^2)/((q:ℝ)-1)) *
        lineCost111 ((q:ℝ)-1) a p := by
  let I := retained112 a p
  let v := exp (-(D:ℝ)/((q:ℝ)-1))
  let L := lineFactor111 q ℓ
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hL : v ≤ L := by
    unfold v L lineFactor111
    rw [←mul_one_div]
    refine (H.axis_upper113 (by positivity) ?_).trans
      (div_le_div_of_nonneg_right ?_ H.qp.le)
    · rw [mul_div_cancel₀ _ hQ.ne',sub_self,abs_zero]
      exact H.tol_bounds.1.le
    linarith only [H.lp,le_self_pow₀ H.lp (by decide : (2:ℕ) ≠ 0)]
  have h₁ := good_mass111 hp a hQ (retained_sub112 a p)
    (fun i hi => (retained_good112 a p i hi).trans H.tol_bounds.2.1)
  have h₂ := bad_mass111 hp ha hQ H.tol_bounds.1 H.tol_bounds.2.1 (retained_bad112 a p)
  have hgood : ∑ i ∈ I, p i*(axis113 D I p i-v)^2 ≤
      L^2 * (18/((q:ℝ)-1)*lineCost111 ((q:ℝ)-1) a p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg L))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (H.axis_lip113 (hp.nn i) (retained_good112 a p i hi)) 2
    rw [sq_abs,mul_pow,sq_abs] at h
    rw [axis113,ite_eq_left hi,mul_left_comm (L^2)]
    exact mul_le_mul_of_nonneg_left h (hp.nn _)
  have hbad : ∑ i ∈ Iᶜ, p i*(axis113 D I p i-v)^2 ≤
      (36/(tol q)^2/((q:ℝ)-1)*lineCost111 ((q:ℝ)-1) a p) * L^2 := by
    have hs (i) (hi : i ∈ Iᶜ) : p i*(axis113 D I p i-v)^2 = p i*v^2 := by
      rw [axis113,ite_eq_right (mem_compl.mp hi),zero_sub,neg_sq]
    rw [sum_congr rfl hs,←sum_mul]
    exact mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le hL 2)
      (sq_nonneg _) ((sum_nonneg fun i _ => hp.nn i).trans h₂)
  have hm : 0 ≤ lineCost111 ((q:ℝ)-1) a p := sum_nonneg fun _ _ => sq_nonneg _
  rw [err111,←sum_add_sum_compl I]
  refine (add_le_add hgood hbad).trans ?_
  calc
    _ = ((18*L^2 + 36*L^2/(tol q)^2)/((q:ℝ)-1)) * lineCost111 ((q:ℝ)-1) a p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)) le_rfl) hQ.le) hm

theorem baseline_cov113 (D : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) :
    (∑ b, baseCell113 D I J t b) =
      D * cov111 t (axis113 D I (lineRow t)) (axis113 D J (lineCol t)) := by
  rw [←change_cov111,mul_sum]
  exact sum_congr rfl fun b _ => (mul_assoc _ _ _)

theorem Scale.baseline_abs113 (H : Scale D q ℓ r) (ht : Law t) (a : Cell q)
    (hs : ∀ b, 0 < t b → compat a b) :
    |∑ b, baseCell113 D (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t b|
      ≤ tol q/100 * Mzero a t := by
  have hr : lineRow t a.1 = 0 :=
    sum_eq_zero fun j _ => (ht.nn (a.1,j)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).1 rfl).elim
  have hc : lineCol t a.2 = 0 :=
    sum_eq_zero fun i _ => (ht.nn (i,a.2)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).2 rfl).elim
  have h₁ := H.axis_err113 (lineRow_law ht) a.1 hr
  have h₂ := H.axis_err113 (col_law111 ht) a.2 hc
  have h := add_le_add h₁ h₂
  rw [←mul_add] at h
  have hL : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  have hD : 0 < D := Nat.cast_pos.mp (show 0 < (D:ℝ) by linarith only [H.dp,H.qp])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  have hb := H.initial_price111 hL hL le_rfl le_rfl
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  rw [baseline_cov113,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hd := (abs_cov111 ht _ _ _ _).trans h
  rw [Nat.cast_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hm)
  rw [mul_assoc]
  exact (le_of_eq (show ((n:ℝ)+1) * _ = ((n:ℝ)+1)/2 * (2 * _) by ring)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

theorem Scale.baseline113 (H : Scale D q ℓ r) (ht : Law t) (a : Cell q)
    (hs : ∀ b, 0 < t b → compat a b) :
    (∑ b, baseCell113 D (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t b)
      ≤ tol q/2 * Mzero a t := by
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_abs_self _).trans ((H.baseline_abs113 ht a hs).trans
    (mul_le_mul_of_nonneg_right (by linarith only [H.tol_bounds.1]) hm))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.axis_err113
#print axioms PaperB.Overlap107.baseline_cov113
#print axioms PaperB.Overlap107.Scale.baseline_abs113
#print axioms PaperB.Overlap107.Scale.baseline113
