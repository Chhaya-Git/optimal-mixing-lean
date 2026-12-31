module
public import Main152

@[expose] public section

/-! Uniform conversion of the refined d/q window into a saving in the
number of colours. The two endpoints and the possible undecided integer
obey the same bound. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1900000

def gain153 (d q : ℕ) : ℝ :=
  let ℓ := log (d:ℝ)
  let L := ℓ - 2*log ℓ + log 2
  (d/L - (q:ℝ)) / (d*log ℓ/ℓ^3)

theorem normalize153 {u z y : ℝ} (hu : 0 < u) (hs : u ≤ 1/10^6)
    (hz : 1-4*u ≤ z) (hz' : z ≤ 1) (hy : |y*z*u-2*u| ≤ 4000*u^2) :
    |y-2| ≤ 4010*u := by
  have he : |y*z-2| ≤ 4000*u := by
    apply le_of_mul_le_mul_right _ hu
    rw [←abs_of_pos hu,←abs_mul,abs_of_pos hu,sub_mul]
    simpa only [sq,mul_assoc] using hy
  have hp : 0 < z := by linarith only [hs,hz]
  have hi : 4008*u ≤ 4010*u*z :=
    by linarith only [mul_le_mul_of_nonneg_left hz hu.le, mul_le_mul_of_nonneg_left hs hu.le, hu]
  apply le_of_mul_le_mul_right _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,sub_mul]
  apply le_trans _ hi
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,hz',hu],
    by linarith only [(abs_le.mp he).2,hz]⟩

theorem gain_bound153 {d q : ℕ} (hl : 10^36 ≤ log (d:ℝ))
    (hq : 2 ≤ q) (h : located141 d q) :
    |gain153 d q - 2| ≤ 4010 * (log (log (d:ℝ))/log d) := by
  let ℓ := log (d:ℝ)
  let u := log ℓ / ℓ
  let L := ℓ - 2*log ℓ + log 2
  let r := (d:ℝ)/q
  change 10^36 ≤ ℓ at hl
  change |(r-L)-2*u| ≤ 4000*u^2 at h
  have hp : 0 < ℓ := by linarith only [hl]
  have hm : 1 ≤ log ℓ := (le_log_iff_exp_le hp).mpr (by linarith only [hl,exp_one_lt_d9])
  have hm' : 0 < log ℓ := zero_lt_one.trans_le hm
  have hu : 0 < u := div_pos hm' hp
  have hs : u ≤ 1/10^6 := (div_le_iff₀ hp).mpr (by linarith only [log_small141 hl])
  have hL : 1-2*u ≤ L/ℓ := by
    rw [le_div_iff₀ hp,sub_mul,one_mul,mul_assoc]
    have he : u*ℓ = log ℓ := div_mul_cancel₀ _ hp.ne'
    unfold L
    linarith only [he,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hLr : L ≤ r := by
    linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hs hu.le,hu]
  have hr : r ≤ ℓ := by
    have hi : r - L ≤ 1/10 := (le_abs_self _).trans (small_shift141 hl h).2
    unfold L at hi
    linarith only [hi,hm,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₀ : 0 < 1-2*u := by linarith only [hs]
  have h₁ : 0 < L/ℓ := h₀.trans_le hL
  have h₂ : L/ℓ ≤ r/ℓ := div_le_div_of_nonneg_right hLr hp.le
  have h₃ : r/ℓ ≤ 1 := (div_le_one hp).mpr hr
  let z := L/ℓ * (r/ℓ)
  have hz : 1-4*u ≤ z :=
    (show 1-4*u ≤ (1-2*u)*(1-2*u) by linarith only [sq_nonneg u]).trans
      (mul_le_mul hL (hL.trans h₂) h₀.le h₁.le)
  have hz' : z ≤ 1 := (mul_le_of_le_one_right h₁.le h₃).trans (h₂.trans h₃)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < (d:ℝ) := by
    by_contra! hle
    unfold ℓ at hp
    rw [le_antisymm hle (Nat.cast_nonneg _),log_zero] at hp
    exact lt_irrefl _ hp
  have hL' : 0 < L := by simpa only [zero_mul] using (lt_div_iff₀ hp).mp h₁
  have heq : gain153 d q * z * u = r - L := by
    change ((d:ℝ)/L-q)/(d*log ℓ/ℓ^3) * (L/ℓ * ((d:ℝ)/q/ℓ)) * (log ℓ/ℓ) = (d:ℝ)/q-L
    field_simp
  apply normalize153 hu hs hz hz'
  rwa [heq]

theorem gain_limit153 : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
    located141 d q → |gain153 d q - 2| < ε := by
  have hl : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  intro ε he
  filter_upwards [hl.eventually (eventually_ge_atTop (10^36:ℝ)),
    (hz.comp hl).eventually (gt_mem_nhds (show 0 < ε/4010 by positivity))] with d hd hu
  intro q hq h
  exact (gain_bound153 hd hq h).trans_lt (by
    change log (log (d:ℝ))/log d < ε/4010 at hu
    linarith only [hu])

theorem endpoint_gain153 : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    ∃ a b, endpoints140 d a b ∧ ∀ q, a ≤ q → q ≤ b → |gain153 d q - 2| < ε := by
  intro ε he
  filter_upwards [gain_limit153 ε he,endpoints141] with d h h'
  obtain ⟨a,b,e,_,hl,_⟩ := h'
  exact ⟨a,b,e,fun q hq hq' => h q (e.lower.1.1.trans hq) (hl q hq hq')⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.normalize153
#print axioms PaperB.Overlap107.gain_bound153
#print axioms PaperB.Overlap107.gain_limit153
#print axioms PaperB.Overlap107.endpoint_gain153
