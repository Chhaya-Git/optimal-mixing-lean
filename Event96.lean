module
public import Main96

@[expose] public section
namespace PaperB.Redraw93
open Real Finset EnsembleY50

/-- One graph event for the initial redraw, the colour class bound,
the spectral estimate and a whole family of masked exposure tests. -/
theorem event96 {V I : Type*} [Fintype V] {d : ℕ} {C₀ : ℝ}
    (hd : 1 < d) (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d))
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (J : Finset I) (p k : I → ℕ) (r H z : I → ℝ) (hj : J.card ≤ Fintype.card V)
    (hp : ∀ j ∈ J, p j ≤ d)
    (L : ∀ j ∈ J, ScheduleR50.rule (Fintype.card V) (p j) (k j) d (r j) (H j) (z j)) :
    uniform d (fun G : Network V =>
      ¬((graphReady d C₀ choiceB G ∧ ObserveU50.Classes G (log d)) ∧
        (Centred45.residual G d ∧ ∀ j ∈ J,
          Masked96.Controlled G (Fin (p j)) (k j) (r j) (H j) (z j)))) ≤
      420010*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hl : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) (log_pos hd'),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),choice.1,hbig]
  refine (UnionH50.two d ?_).trans
    ((add_le_add (joint95 hm hd hn choice.1 hbig hc)
      (Masked96.joint_bound hd hl hm hn J p k r H z hj hp L)).trans ?_)
  · exact fun _ h => not_and_or.mp h
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hpow : (d:ℝ)^3 ≤ (d:ℝ)^5*(log d)^2 :=
      (pow_le_pow_right₀ hd'.le (by decide : 3 ≤ 5)).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (show 1 ≤ log (d:ℝ) by linarith only [hl])))
    linarith only [hpow]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.event96
