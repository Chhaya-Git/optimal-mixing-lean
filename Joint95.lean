module
public import Users95
public import Inputs94
public import Action94

@[expose] public section

namespace PaperB.Redraw93
open Real EnsembleY50

/-- One graph satisfies the redraw hypotheses and the independent-set
bound simultaneously over all palettes. -/
theorem joint95 {V : Type*} [Fintype V] {d : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    uniform d (fun G : Network V =>
      ¬(graphReady d C₀ B G ∧ ObserveU50.Classes G (log d))) ≤
      420001*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hl' : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) hp, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hB, hl]
  refine (UnionH50.two d ?_).trans
    ((add_le_add (inputs94 hh hd hn hB hl hc) (users95 hd hl' hn)).trans ?_)
  · exact fun _ h => not_and_or.mp h
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hpow : (d:ℝ) ≤ (d:ℝ)^5*(log d)^2 :=
      (le_self_pow₀ hd'.le (by decide : 5 ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (show 1 ≤ log (d:ℝ) by linarith only [hl'])))
    linarith only [hpow]

theorem palette95 {d q : ℕ} (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (h : Tables92.inBand d q) :
    (q:ℝ)*log d ≤ 2*d ∧ 1000000*log (d:ℝ) ≤ d := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  obtain ⟨hq,hw⟩ := h
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  constructor
  · have ht := log_le_sub_one_of_pos (show 0 < log (d:ℝ)/8 by positivity)
    rw [log_div hp.ne' (by norm_num)] at ht
    have hm : log (d:ℝ)/2 ≤ (d:ℝ)/q := by
      linarith only [hl, (abs_le.mp hw).1, ht, log_le_sub_one_of_pos
        (show (0:ℝ) < 8 by norm_num), log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    linarith only [(le_div_iff₀ hq').mp hm]
  · have hm := MarginU50.power hl (by decide : 1 ≤ 100)
    rw [exp_log (zero_lt_one.trans hd'), pow_one] at hm
    norm_num at hm
    exact hm

end PaperB.Redraw93
#print axioms PaperB.Redraw93.joint95
#print axioms PaperB.Redraw93.palette95
