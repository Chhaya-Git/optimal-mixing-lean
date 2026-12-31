module
public import MaskJoint96

@[expose] public section

namespace PaperB.Masked96
open Finset Real EnsembleY50

/-- Any family of at most n tests costs at most 1/n beyond the single
spectral exception. The tests can index both palettes and grid levels. -/
theorem joint_bound {V I : Type*} [Fintype V] {d : ℕ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (J : Finset I) (p k : I → ℕ) (r H z : I → ℝ) (hj : J.card ≤ Fintype.card V)
    (hp : ∀ j ∈ J, p j ≤ d)
    (L : ∀ j ∈ J, ScheduleR50.rule (Fintype.card V) (p j) (k j) d (r j) (H j) (z j)) :
    uniform d (fun G : Network V =>
      ¬(Centred45.residual G d ∧
        ∀ j ∈ J, Controlled G (Fin (p j)) (k j) (r j) (H j) (z j))) ≤
      9*(d:ℝ)^3/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hv : (0:ℝ) < Fintype.card V := (show 0 < (d:ℝ)^6*log d by positivity).trans_le hn
  have he : (Fintype.card V:ℝ) ≤ exp (Fintype.card V*log d) := by
    linarith only [mul_le_mul_of_nonneg_left hl' hv.le,
      add_one_le_exp ((Fintype.card V:ℝ)*log d)]
  have hj' : (J.card:ℝ)*exp (-2*Fintype.card V*log d) ≤ 1/(Fintype.card V:ℝ) := by
    rw [show -2*(Fintype.card V:ℝ)*log d =
      -((Fintype.card V:ℝ)*log d + Fintype.card V*log d) by ring,exp_neg,exp_add,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hv,one_mul]
    exact mul_le_mul ((Nat.cast_le.mpr hj).trans he) he hv.le (exp_pos _).le
  apply (joint hd hl hm hn J p k r H z hp L).trans
  refine (add_le_add le_rfl hj').trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [one_le_pow₀ hd'.le (n:=3)]) hv.le

end PaperB.Masked96
#print axioms PaperB.Masked96.joint_bound
