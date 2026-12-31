module
public import Event96

@[expose] public section

namespace PaperB.Redraw93
open Real Penalty87

/-- Rounding the initial cutoff up preserves the budget and gives a
valid integer threshold no larger than the active palette. -/
theorem threshold97 {p : ℕ} {c ℓ d : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hl : 10^36 ≤ ℓ) (hsize : 4 ≤ c*ℓ)
    (hd : d = exp ℓ) (hp : 0 < p) (hlo : ℓ/2 ≤ d/p) (hup : d/p ≤ 2*ℓ) :
    let k := ⌈c*ℓ⌉₊
    2 ≤ k ∧ k ≤ p ∧ (p:ℝ) ≤ d ∧ 3+(d/p)/((k:ℝ)-1) ≤ 3+4/c := by
  intro k
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hceil : c*ℓ ≤ k := Nat.le_ceil _
  have hk : (2:ℝ) ≤ k := by linarith only [hceil,hsize]
  have hd₂ : 2*ℓ^2 ≤ d := by
    rw [hd]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ℓ)).trans
      (MarginU50.power hl (by decide : 2 ≤ 100))
  have hlp : ℓ ≤ (p:ℝ) := by
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hd₂, (div_le_iff₀ hp₀).mp hup]
  refine ⟨by exact_mod_cast hk, Nat.ceil_le.mpr ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_left hl₀.le hc').trans hlp
  · exact (one_le_div hp₀).mp ((by linarith only [hl] : 1 ≤ ℓ/2).trans hlo)
  · have hk₀ : 0 < (k:ℝ)-1 := by linarith only [hk]
    suffices d/p/((k:ℝ)-1) ≤ 4/c by linarith only [this]
    apply (div_le_div_iff₀ hk₀ hc).mpr
    linarith only [mul_le_mul_of_nonneg_right hup hc.le, hsize, hceil]

/-- The load remains in the required range throughout the initial
target-class removals. -/
theorem palette97 {d q j : ℕ} {C₀ t : ℝ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hc : 4*C₀ ≤ log (log d)) (hc' : 0 ≤ C₀)
    (hq : Penalty87.eligible d (log d) q) (hj : j < deletionLimit q)
    (ht : 1-C₀/log d ≤ t) (ht' : t ≤ 1-(j:ℝ)/deletionLimit q) :
    let p := q-j
    0 < p ∧ log d/2 ≤ (d:ℝ)/p ∧ (d:ℝ)/p ≤ 2*log d ∧
      (d:ℝ)/p ≤ log d-2*log (log d)+(2+4*C₀) := by
  intro p
  have hb : Tables92.inBand d q := ⟨hq.1, hq.2.1⟩
  obtain ⟨hp,hload,hB⟩ := palette96 hl hc hc' hb hj ht ht'
  refine ⟨Nat.cast_pos.mp hp, ?_, ?_, hload⟩
  · have hpq : (p:ℝ) ≤ q := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hqℓ := (palette95 hd hl hb).1
    apply (le_div_iff₀ hp).mpr
    linarith only [hqℓ, mul_le_mul_of_nonneg_right hpq
      (show 0 ≤ log (d:ℝ) by linarith only [hl])]
  · have hlog := log_nonneg (show 1 ≤ log (d:ℝ) by linarith only [hl])
    dsimp only [p]
    linarith only [hlog,hB,hload]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.threshold97
#print axioms PaperB.Redraw93.palette97
