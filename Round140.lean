module
public import Common139

@[expose] public section

/-! Rounding a target density to an integer palette costs at most
(log d)²/d in density, uniformly over the transition band. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
variable {d : ℕ}

theorem precision140 (hl : 10^36 ≤ log (d:ℝ)) : (log (d:ℝ))^2/d ≤ 1/100 := by
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  rw [div_le_iff₀ hd]
  have h := MarginU50.power hl (by decide : 2 ≤ 100)
  rw [exp_log hd] at h
  linarith only [h,hd]

theorem ceiling140 {u : ℝ} (hl : 10^36 ≤ log (d:ℝ))
    (hu : |u - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10) :
    2 ≤ ⌈(d:ℝ)/u⌉₊ ∧ -((log (d:ℝ))^2/d) ≤ (d:ℝ)/⌈(d:ℝ)/u⌉₊ - u ∧
      (d:ℝ)/⌈(d:ℝ)/u⌉₊ - u ≤ 0 := by
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  obtain ⟨hlo,hhi,_⟩ := band_rate108 hl hu
  have hp : 0 < u := by linarith only [hlo,hl]
  have hb := Penalty87.huge_linear (Real.exp_log hd) (by linarith only [hl])
  let q := ⌈(d:ℝ)/u⌉₊
  have hq : (d:ℝ)/u ≤ (q:ℝ) := Nat.le_ceil _
  have hq' : (2:ℝ) ≤ q :=
    (le_div_iff₀ hp).mpr (by linarith only [hhi,hb,hl]) |>.trans hq
  have hpos : (0:ℝ) < q := by linarith only [hq']
  have hceil : (q:ℝ) < (d:ℝ)/u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbudget : ((q:ℝ)-1)*u ≤ d :=
    (le_div_iff₀ hp).mp (by linarith only [hceil])
  have hupper : (d:ℝ)/q ≤ u :=
    (div_le_iff₀' hpos).mpr ((div_le_iff₀ hp).mp hq)
  refine ⟨by exact_mod_cast hq',?_,sub_nonpos.mpr hupper⟩
  have hgap : u - (d:ℝ)/q ≤ u/q := by
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hpos]
    linarith only [hbudget]
  have hprice : u / (q:ℝ) ≤ u^2 / d := by
    rw [div_le_div_iff₀ hpos hd]
    have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hq) hp.le
    linarith only [he]
  have h := (hgap.trans hprice).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hhi 2) hd.le)
  change -((log (d:ℝ))^2/d) ≤ (d:ℝ)/q - u
  linarith only [h]

theorem round140 (hl : 10^36 ≤ log (d:ℝ)) :
    ∃ q : ℕ, 2 ≤ q ∧ 9/100 ≤ (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ∧
      (d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2) ≤ 1/10 := by
  let u := log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + 1/10
  obtain ⟨hq,hlo,hhi⟩ := ceiling140 (u:=u) hl (by unfold u; rw [add_sub_cancel_left,abs_of_pos (by norm_num)])
  refine ⟨⌈(d:ℝ)/u⌉₊,hq,?_,?_⟩
  · unfold u at *
    linarith only [hlo,precision140 hl]
  unfold u at *
  linarith only [hhi]

theorem center140 (hl : 10^36 ≤ log (d:ℝ)) :
    let u := log (d:ℝ) - 2*log (log (d:ℝ)) + log 2
    2 ≤ ⌈(d:ℝ)/u⌉₊ ∧ -(1/100) ≤ (d:ℝ)/⌈(d:ℝ)/u⌉₊ - u ∧
      (d:ℝ)/⌈(d:ℝ)/u⌉₊ - u ≤ 0 := by
  intro u
  obtain ⟨hq,hlo,hhi⟩ := ceiling140 (u:=u) hl (by unfold u; rw [sub_self,abs_zero]; norm_num)
  exact ⟨hq,(neg_le_neg (precision140 hl)).trans hlo,hhi⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.precision140
#print axioms PaperB.Overlap107.ceiling140
#print axioms PaperB.Overlap107.round140
#print axioms PaperB.Overlap107.center140
