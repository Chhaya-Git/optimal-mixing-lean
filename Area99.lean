module
public import Main98
public import Small99

@[expose] public section

namespace PaperB.Clear97
open Real Penalty87

/-- The smaller set of target classes leaves room for adding the
prescribed vertices back before the exposure tests. -/
theorem area99 {n q a u z j d : ℕ} {ℓ : ℝ}
    (hn : 0 < (n:ℝ)) (hd : 1 ≤ (d:ℝ)) (hl : 10^36 ≤ ℓ) (hq : ℓ ≤ (q:ℝ))
    (hj : j < 74*q/100) (hs : a*(74*q/100) ≤ (74*q/100-j)*u) (hu : u ≤ n)
    (hw : ((n-u:ℕ):ℝ) ≤ (n:ℝ)/(2*(d:ℝ)*ℓ^10)) (hz : z ≤ a+(n-u)) :
    j < Penalty87.deletionLimit q ∧ (z:ℝ)/n ≤ 1-(j:ℝ)/Penalty87.deletionLimit q := by
  let k := 74*q/100
  let m := deletionLimit q
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₂ : 50 ≤ ℓ^10 :=
    (show 50 ≤ ℓ by linarith only [hl]).trans (le_self_pow₀ hl₁ (by decide : 10 ≠ 0))
  have hden : 100 ≤ 2*(d:ℝ)*ℓ^10 := by
    linarith only [hl₂,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ℓ^10)]
  rw [Nat.cast_sub hu] at hw
  have hfree : 99/100*(n:ℝ) ≤ u := by
    have h := hw.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hden)
    linarith only [h]
  have hq₁ : 0 < (q:ℝ) := by linarith only [hq,hl]
  have hq₀ := Nat.cast_pos.mp hq₁
  have hkm : 100*k ≤ 99*m := by unfold k m deletionLimit; omega
  have hjk : j < k := hj
  have hjm : j < m := by omega
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₁ : 100*(k:ℝ) ≤ 99*m := by exact_mod_cast hkm
  have hroom : (n:ℝ)*k ≤ (u:ℝ)*m := by
    linarith only [mul_le_mul_of_nonneg_left hm₁ hn.le,
      mul_le_mul_of_nonneg_right hfree hm₀.le]
  have hs' : (a:ℝ)*k ≤ ((k:ℝ)-j)*u := by
    rw [← Nat.cast_sub hjk.le]
    exact_mod_cast hs
  have hz' : (z:ℝ) ≤ (a:ℝ)+((n:ℝ)-u) := by
    rw [← Nat.cast_sub hu]
    exact_mod_cast hz
  have hskip : (j:ℝ)*u ≤ ((n:ℝ)-z)*k := by
    linarith only [hs',mul_le_mul_of_nonneg_right hz' hk₀.le]
  refine ⟨hjm,?_⟩
  change (z:ℝ)/n ≤ 1-(j:ℝ)/m
  rw [div_le_iff₀ hn, sub_mul, one_mul, le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hm₀]
  apply le_of_mul_le_mul_right _ hk₀
  linarith only [mul_le_mul_of_nonneg_right hskip hm₀.le,
    mul_le_mul_of_nonneg_left hroom (Nat.cast_nonneg (α:=ℝ) j)]

/-- The two parts of the comparison palette together use at most
72 percent of the original palette. -/
theorem reserve99 {q Q : ℕ} {ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (hu : (Q:ℝ) ≤ (1+2/ℓ)*q) : 100*spare99 Q ≤ 72*q := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have h₁ : 2/ℓ ≤ 1/215 := (div_le_iff₀ hl₀).mpr (by linarith only [hl])
  have h₂ : 215*(Q:ℝ) ≤ 216*q := by
    linarith only [hu,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) q)]
  have h₃ : 215*Q ≤ 216*q := by exact_mod_cast h₂
  unfold spare99 PaletteBK50.count
  omega

end PaperB.Clear97
#print axioms PaperB.Clear97.area99
#print axioms PaperB.Clear97.reserve99
