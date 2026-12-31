module
public import Main98
public import ProbabilityZ50

@[expose] public section

noncomputable section
namespace PaperB.Clear97
open Real

/-- One comparison palette for the whole transition band at degree d. -/
def comparison99 (d : ℕ) (ℓ : ℝ) := ⌈(d:ℝ)/RangeF50.limit ℓ⌉₊

theorem limit99 {n d : ℕ} {ℓ : ℝ} (H : ScopeH50.Data n d ℓ) :
    ℓ/5 ≤ RangeF50.limit ℓ := by
  unfold RangeF50.limit
  linarith only [H.hl, (DensityM50.logarithm H).2, log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

theorem range99 {n d : ℕ} {ℓ : ℝ} (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6 ≤ n) :
    RangeF50.Range n d (comparison99 d ℓ) ℓ := by
  have hL : 1 ≤ RangeF50.limit ℓ := by linarith only [limit99 H, H.hl]
  have hL₀ := zero_lt_one.trans_le hL
  have hceil : (d:ℝ)/RangeF50.limit ℓ ≤ comparison99 d ℓ := Nat.le_ceil _
  have hq : (0:ℝ) < comparison99 d ℓ := (div_pos H.hd hL₀).trans_le hceil
  have hqd : comparison99 d ℓ ≤ d := Nat.ceil_le.mpr (div_le_self H.hd.le hL)
  exact ⟨H,hn,Nat.cast_pos.mp hq,by omega,(div_le_iff₀ hq).mpr ((div_le_iff₀' hL₀).mp hceil)⟩

/-- The comparison palette contains every eligible palette and grows
each one by a factor of at most 1+2/ℓ, including the rounding. -/
theorem compare99 {n d q : ℕ} {ℓ : ℝ} (H : ScopeH50.Data n d ℓ)
    (hq : Penalty87.eligible d ℓ q) :
    ℓ ≤ (q:ℝ) ∧ q ≤ comparison99 d ℓ ∧
      (comparison99 d ℓ:ℝ) ≤ (1+2/ℓ)*q ∧ (d:ℝ)/q ≤ ℓ := by
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le hq.1)
  have hL := limit99 H
  have hL₀ : 0 < RangeF50.limit ℓ := by linarith only [H.hl,hL]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hq.2.1
  have hupper : (d:ℝ)/q ≤ ℓ := by
    linarith only [hhi,(DensityM50.logarithm H).1,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd₂ : ℓ^2 ≤ (d:ℝ) := by
    rw [← H.log]
    exact (le_mul_of_one_le_left (sq_nonneg ℓ) (by norm_num)).trans
      (MarginU50.power H.min (by decide))
  have hqℓ : ℓ ≤ (q:ℝ) := by
    apply le_of_mul_le_mul_left _ H.hℓ
    linarith only [hd₂,(div_le_iff₀ hq₀).mp hupper]
  refine ⟨hqℓ,?_,?_,hupper⟩
  · have hlow : RangeF50.limit ℓ ≤ (d:ℝ)/q := by
      unfold RangeF50.limit
      linarith only [hlo]
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil ((d:ℝ)/RangeF50.limit ℓ))
    exact (le_div_iff₀' hL₀).mpr ((le_div_iff₀ hq₀).mp hlow)
  · have hadj : (d:ℝ)/q ≤ RangeF50.limit ℓ*(1+1/ℓ) := by
      have hstep : 1/5 ≤ RangeF50.limit ℓ/ℓ :=
        (le_div_iff₀ H.hℓ).mpr (by linarith only [hL])
      rw [mul_add,mul_one,← mul_div_assoc,mul_one]
      unfold RangeF50.limit at *
      linarith only [hstep,hhi]
    have hpre : (d:ℝ)/RangeF50.limit ℓ ≤ (1+1/ℓ)*q := by
      rw [div_le_iff₀' hL₀, ← mul_assoc]
      exact (div_le_iff₀ hq₀).mp hadj
    have hround : (comparison99 d ℓ:ℝ) < (d:ℝ)/RangeF50.limit ℓ+1 :=
      Nat.ceil_lt_add_one (div_nonneg H.hd.le hL₀.le)
    exact hround.le.trans
      ((add_le_add hpre ((one_le_div H.hℓ).mpr hqℓ)).trans_eq (by ring))

end PaperB.Clear97
#print axioms PaperB.Clear97.limit99
#print axioms PaperB.Clear97.range99
#print axioms PaperB.Clear97.compare99
