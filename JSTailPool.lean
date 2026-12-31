module
public import JSTailRisk

@[expose] public section

/-! Direct bound for the number of stubs in a pool whose vertices are
vulnerable, avoiding a union over all possible sets of deleted vertices.
This is an independent-experiment bound before conditioning on totals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
set_option maxHeartbeats 1600000
variable {q d n : ℕ} {p : Fin q → ℝ} {i j : Fin q} {V : Type} [Fintype V] [DecidableEq V]

theorem risk_tilt (hd : 0 < d) (hz : coreZone150 d q)
    (hf : poolFloor d i p) (hj : j ≠ i) :
    ∃ s : ℝ, 0 ≤ s ∧ (d:ℝ)*(p j*(exp s-1)) ≤ tilt d q/2 ∧
      (2/5)*tilt d q ≤ s*(d*p j) := by
  obtain ⟨ha,hu,_,_⟩ := parameters hd hz
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have h₁ : 0 < (q:ℝ)*p j := by linarith only [hu,hf j hj]
  have hp : 0 < p j := pos_of_mul_pos_right h₁ hq.le
  let x := fraction d q / (2*(q:ℝ)*p j)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/4 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,hf j hj]
  have hy : 0 < 1+x := by positivity
  have he : (d:ℝ)*(p j*x) = tilt d q/2 := by
    unfold x tilt
    field_simp
  refine ⟨log (1+x),log_nonneg (by linarith),?_,?_⟩
  · rw [exp_log hy,add_sub_cancel_left,he]
  have hl : (4/5)*x ≤ log (1+x) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hy)
    rw [←one_div,le_sub_comm,div_le_iff₀ hy]
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx]
  linarith only [he,mul_le_mul_of_nonneg_right hl (show 0 ≤ (d:ℝ)*p j by positivity)]

theorem risk_mgf (hd : 0 < d) (hz : coreZone150 d q) (hp : Law p)
    (hf : poolFloor d i p) {s : ℝ} (hs : 0 ≤ s)
    (hc : (d:ℝ)*(p j*(exp s-1)) ≤ tilt d q/2) :
    (∑ w : Word q d, iid118 (marked (fraction d q) p) w * exp (s * risk i j w)) ≤
      exp (fraction d q / 2) := by
  let μ := marked (fraction d q) p
  let ν := weight j s μ
  have hμ := iid_law (V:=Fin d) (marked_class hd hz hp)
  calc
    _ ≤ (∑ w : Word q d, iid118 μ w) + mass (iid118 (V:=Fin d) ν) (vulnerable i) := by
      rw [mass,←sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      unfold risk
      by_cases b : vulnerable i w
      · rw [ite_eq_left b,ite_eq_left b,show iid118 ν w = _ from weight_iid j s μ w]
        exact le_add_of_nonneg_left (hμ.nn w)
      rw [ite_eq_right b,ite_eq_right b,mul_zero,exp_zero,mul_one,add_zero]
    _ ≤ 1 + fraction d q / 2 :=
      add_le_add hμ.total.le (risk_word hd hz hp hf hs hc)
    _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _

theorem sum_tail {A : Type} [Fintype A] {μ : A → ℝ} (hμ : Law μ) (X : A → ℝ)
    {s a : ℝ} (hs : 0 ≤ s) (h : (∑ x, μ x * exp (s*X x)) ≤ exp a) (b : ℝ) :
    mass (iid118 μ) (fun w : V → A => b ≤ ∑ v, X (w v)) ≤
      exp (Fintype.card V * a - s*b) := by
  have he : (∑ w : V → A, iid118 μ w * exp (s*(∑ v, X (w v)))) =
      (∑ x, μ x * exp (s*X x))^Fintype.card V := by
    let f := fun x => μ x * exp (s*X x)
    have hw (w : V → A) : iid118 μ w * exp (s*(∑ v, X (w v))) = ∏ v, f (w v) := by
      unfold f iid118
      rw [mul_sum,exp_sum,prod_mul_distrib]
    rw [sum_congr rfl (fun w _ => hw w),←Fintype.prod_sum (fun _ : V => f),prod_const,card_univ]
  rw [exp_sub,le_div_iff₀ (exp_pos _),mass,sum_mul,exp_nat_mul]
  have hp : 0 ≤ ∑ x, μ x * exp (s*X x) :=
    sum_nonneg fun _ _ => mul_nonneg (hμ.nn _) (exp_pos _).le
  apply le_trans _ (pow_le_pow_left₀ hp h (Fintype.card V))
  rw [←he]
  refine sum_le_sum fun w _ => ?_
  have hw := (iid_law (V:=V) hμ).nn w
  split
  · rename_i hb
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hs)) hw
  rw [zero_mul]
  exact mul_nonneg hw (exp_pos _).le

/-- If the expected size of pool i to j is N, the chance that vulnerable
vertices in class i contribute at least 1.2 a N stubs is exponentially
small at the required scale. -/
theorem risk_tail (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i) :
    mass (classLaw d p) (fun w : V → Word q d =>
      (6/5)*fraction d q*(Fintype.card V * (d*p j)) ≤ ∑ v, risk i j (w v)) ≤
      exp (-(fraction d q * Fintype.card V)*tilt d q/5) := by
  obtain ⟨s,hs,hc,hl⟩ := risk_tilt hd hz hf hj
  obtain ⟨ha,_,ht,_⟩ := parameters hd hz
  apply le_trans (sum_tail (V:=V) (iid_law (marked_class hd hz hp)) (risk i j)
    hs (risk_mgf hd hz hp hf hs hc) _)
  rw [exp_le_exp]
  have hnn : 0 ≤ fraction d q * Fintype.card V := by positivity
  linarith only [mul_le_mul_of_nonneg_left hl hnn,mul_le_mul_of_nonneg_left ht hnn,hnn]

theorem risk_penalty (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i)
    (hn : (n:ℝ)/(2*q) ≤ Fintype.card V) :
    mass (classLaw d p) (fun w : V → Word q d =>
      (6/5)*fraction d q*(Fintype.card V * (d*p j)) ≤ ∑ v, risk i j (w v)) ≤
      exp (-(n:ℝ)*(penalty150 d q / 10)) := by
  apply (risk_tail hd hz hp hf hj).trans
  obtain ⟨ha,_,ht,_⟩ := parameters hd hz
  have he : (n:ℝ)*(penalty150 d q / 10) =
      fraction d q * ((n:ℝ)/(2*q)) * tilt d q / 5 := by
    unfold tilt penalty150 fraction
    ring
  rw [exp_le_exp,neg_mul,neg_div,neg_mul,neg_le_neg_iff,he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn ha) (by linarith only [ht])) (by norm_num)

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.risk_tilt
#print axioms PaperB.Overlap107.JSTail.risk_mgf
#print axioms PaperB.Overlap107.JSTail.sum_tail
#print axioms PaperB.Overlap107.JSTail.risk_tail
#print axioms PaperB.Overlap107.JSTail.risk_penalty
