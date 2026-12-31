module
public import JSTailClass

@[expose] public section

/-! Lower tail for the early stubs in the same independent class
experiment as the direct risk bound. Both tails have a common exponent. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
set_option maxHeartbeats 1250000
variable {q d n : ℕ} {p : Fin q → ℝ} {i j : Fin q} {V : Type} [Fintype V] [DecidableEq V]

theorem early_mgf (hd : 0 < d) (hz : coreZone150 d q) (hp : Law p) (j : Fin q) :
    (∑ w : Word q d, iid118 (marked (fraction d q) p) w * exp ((1/20) * (-early j w))) ≤
      exp (-(fraction d q * (d*p j))/7) := by
  let E := fun b => b = (j,true)
  have h := mgf (V:=Fin d) (marked_class hd hz hp) E (-(1/20))
  have he : mass (marked (fraction d q) p) E = p j * (3*fraction d q) := by
    unfold mass E
    rw [sum_eq_single (j,true)]
    · simp [marked]
    · intro b _ hb
      exact ite_eq_right hb
    simp
  have hu : exp (-(1/20)) ≤ 20/21 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/20)]
  rw [Fintype.card_fin,he] at h
  simp only [neg_mul] at h
  simp only [mul_neg,early]
  apply h.trans
  rw [exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ (d:ℝ)*(p j * (3*fraction d q)) from
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp.nn _) (mul_nonneg (by norm_num)
      (parameters hd hz).1)))
  linarith only [ht]

theorem early_tail (hd : 0 < d) (hz : coreZone150 d q) (hp : Law p) (j : Fin q) :
    mass (classLaw d p) (fun w : V → Word q d =>
      (∑ v, early j (w v)) ≤ (27/10)*fraction d q*(Fintype.card V * (d*p j))) ≤
      exp (-(fraction d q * (Fintype.card V * (d*p j))) / 128) := by
  let b := (27/10)*fraction d q*(Fintype.card V * (d*p j))
  have hh := sum_tail (V:=V) (iid_law (marked_class hd hz hp)) (fun w => -early j w)
    (by norm_num : (0:ℝ) ≤ 1/20) (early_mgf hd hz hp j) (-b)
  simp only [sum_neg_distrib,neg_le_neg_iff] at hh
  apply hh.trans
  unfold b
  rw [exp_le_exp]
  have ha := (parameters hd hz).1
  have hj := hp.nn j
  linarith only [show 0 ≤ fraction d q * (Fintype.card V * (d*p j)) by positivity]

theorem early_common (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i) :
    mass (classLaw d p) (fun w : V → Word q d =>
      (∑ v, early j (w v)) ≤ (27/10)*fraction d q*(Fintype.card V * (d*p j))) ≤
      exp (-(Fintype.card V:ℝ)*((fraction d q)^2*d/q)/64) := by
  apply (early_tail hd hz hp j).trans
  obtain ⟨ha,hu,_,_⟩ := parameters hd hz
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have h₁ : 2*fraction d q/(q:ℝ) ≤ p j := by
    rw [div_le_iff₀ hq]
    linarith only [hf j hj,hu]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ fraction d q * ((Fintype.card V:ℝ)*d) by positivity)
  rw [exp_le_exp]
  linear_combination h₂ / 128

theorem risk_common (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i) :
    mass (classLaw d p) (fun w : V → Word q d =>
      (6/5)*fraction d q*(Fintype.card V * (d*p j)) ≤ ∑ v, risk i j (w v)) ≤
      exp (-(Fintype.card V:ℝ)*((fraction d q)^2*d/q)/64) := by
  apply (risk_tail hd hz hp hf hj).trans
  have ha := (parameters hd hz).1
  rw [exp_le_exp,tilt]
  have hnn : 0 ≤ (Fintype.card V:ℝ)*((fraction d q)^2*d/q) := by positivity
  linear_combination (59/320) * hnn

theorem mass_or {A : Type} [Fintype A] {μ : A → ℝ} (hμ : Law μ) (E F : A → Prop) :
    mass μ (fun x => E x ∨ F x) ≤ mass μ E + mass μ F := by
  rw [mass,mass,mass,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx := hμ.nn x
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hx]

/-- The two directed pool failures are controlled directly in the
independent experiment. No event concerning a deletion set is needed. -/
theorem class_bound (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i) :
    mass (classLaw (V:=V) d p) (classBad d i j (fraction d q) p) ≤
      2 * exp (-(Fintype.card V:ℝ)*((fraction d q)^2*d/q)/64) := by
  rw [two_mul]
  have hμ : Law (classLaw (V:=V) d p) := iid_law (iid_law (marked_class hd hz hp))
  exact (mass_or hμ _ _).trans (add_le_add
    (early_common hd hz hp hf hj) (risk_common hd hz hp hf hj))

theorem class_global (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) (hj : j ≠ i)
    (hn : (n:ℝ)/(2*q) ≤ Fintype.card V) :
    mass (classLaw (V:=V) d p) (classBad d i j (fraction d q) p) ≤
      2 * exp (-(n:ℝ)*(penalty150 d q / 128)) := by
  apply (class_bound hd hz hp hf hj).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have h := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ (fraction d q)^2*d/(q:ℝ) by positivity)
  unfold fraction at *
  unfold penalty150
  linear_combination h / 64

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.early_mgf
#print axioms PaperB.Overlap107.JSTail.early_tail
#print axioms PaperB.Overlap107.JSTail.early_common
#print axioms PaperB.Overlap107.JSTail.risk_common
#print axioms PaperB.Overlap107.JSTail.mass_or
#print axioms PaperB.Overlap107.JSTail.class_bound
#print axioms PaperB.Overlap107.JSTail.class_global
