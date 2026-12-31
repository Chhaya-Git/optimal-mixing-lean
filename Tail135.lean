module
public import Main134

@[expose] public section

/-! The normalized count is bounded from above and away from zero
in probability. Thus the unscaled logarithmic error is tight, with the
event that the count vanishes accounted for separately. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1600000

private theorem two_tails135 {V : Type} [Fintype V] (d : ℕ)
    (P A B : Network V → Prop) (h : ∀ G, P G → A G ∨ B G) :
    EnsembleY50.uniform d P ≤ EnsembleY50.uniform d A + EnsembleY50.uniform d B := by
  unfold EnsembleY50.uniform
  rw [←add_div,←sum_boole,←sum_boole,←sum_boole,←sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  by_cases hp : P G
  · rcases h G hp with ha | hb
    · rw [ite_eq_left hp,ite_eq_left ha]
      split <;> norm_num
    rw [ite_eq_left hp,ite_eq_left hb]
    split <;> norm_num
  rw [ite_eq_right hp]
  split_ifs <;> norm_num

private theorem log_tail135 {y r z t : ℝ} (hz : 0 < z)
    (h : y = 0 ∨ |log z| + |log t| + 1 ≤ |log y - r|) :
    exp (-r) * y ≤ z ∨ t ≤ exp (-r) * y := by
  by_contra! h'
  have hy : 0 < y := pos_of_mul_pos_right (hz.trans h'.1) (exp_pos _).le
  have hlow := log_lt_log hz h'.1
  have hupp := log_lt_log (hz.trans h'.1) h'.2
  rw [log_mul (exp_pos _).ne' hy.ne',log_exp] at hlow hupp
  apply (h.resolve_left hy.ne').not_gt
  exact abs_lt.mpr ⟨by linarith [neg_le_abs (log z),abs_nonneg (log t)],
    by linarith [le_abs_self (log t),abs_nonneg (log z)]⟩

theorem tight135 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G = 0 ∨ K ≤ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q|) < η := by
  intro η hη
  obtain ⟨z,hz,hsmall⟩ := small_if131 hq hl hb hs hu (η/2) (half_pos hη)
  obtain ⟨_,_,_,B,_,_,_,hB,hlarge⟩ := simple_count124 hq hl hb hs
  let t := 4*B/η
  have ht : 0 < t := by unfold t; positivity
  have hc : B/t < η/2 := by
    rw [div_lt_iff₀ ht,show η/2*t = 2*B by unfold t; field_simp; norm_num]
    linarith only [hB]
  refine ⟨|log z| + |log t| + 1,by positivity,?_⟩
  filter_upwards [hsmall,hlarge] with n hn hL
  have hh := (hL.2.2.2 t ht).trans_lt hc
  refine lt_of_le_of_lt (two_tails135 d _ _ _ ?_) ((add_lt_add hn hh).trans_eq (add_halves η))
  intro G h
  exact log_tail135 hz h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tight135
