module
public import AvoidLaw112

@[expose] public section

/-! Coverage with a forbidden set of cells and independently chosen
omitted requirements. The cost is the exact avoidance probability
times the same small factor as for deleting eight requirements. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J U V : Finset (Fin q)}

theorem Scale.avoid_power112 (H : Scale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : forbiddenMass112 t F ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*(1-forbiddenMass112 t F)^d * covChance111 t d I J := by
  have hx : forbiddenMass112 t F < 1 :=
    hp.trans_lt ((div_lt_iff₀ H.qp).mpr (by linarith only [H.many]))
  obtain ⟨hs,h⟩ := conditioned_law112 ht F hx
  have hb := H.thinned112 ht hd hd' hI hJ hU hV hc hs (forbidden_nn112 ht F) hp h
  rw [condition_chance112 F hx,mul_comm (1+tol q/2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr hx.le) _)

theorem Scale.avoid_cells112 (H : Scale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : forbiddenMass112 t F ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*exp (-(d:ℝ)*forbiddenMass112 t F)*covChance111 t D I J := by
  have hτ := H.tol_bounds.1
  have hx : forbiddenMass112 t F ≤ 1 :=
    hp.trans ((div_le_iff₀ H.qp).mpr (by linarith only [H.many]))
  have he : (1-forbiddenMass112 t F)^d ≤ exp (-(d:ℝ)*forbiddenMass112 t F) := by
    rw [neg_mul,←mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx)
      (by linarith only [add_one_le_exp (-forbiddenMass112 t F)]) d
  exact (H.avoid_power112 ht hd hd' hI hJ hU hV hc F hp).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
      (cov_steps111 ht I J hd) (cov_nn111 ht _ _ _) (by positivity))

theorem Scale.arbitrary_forbidden112 (H : Scale D q ℓ r) (ht : Law t)
    (hlo : D-4 ≤ d) (hhi : d ≤ D)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : (∑ b, if F b then t b else 0) ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*exp (-(d:ℝ)*(∑ b, if F b then t b else 0))*covChance111 t D I J :=
  H.avoid_cells112 ht hhi (by omega) hI hJ hU hV hc F hp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.avoid_power112
#print axioms PaperB.Overlap107.Scale.avoid_cells112
#print axioms PaperB.Overlap107.Scale.arbitrary_forbidden112
