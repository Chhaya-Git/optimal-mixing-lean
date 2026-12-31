module
public import Defs144
public import Precision141

@[expose] public section

/-! Reserving four blocks of ceiling d^(3/4) colours and a single
additional name changes the density by at most 0.02 in the sampler. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

theorem reserve_size146 {ℓ : ℝ} (hl : 10^36 ≤ ℓ) :
    100*((4*⌈(exp (ℓ/4))^3⌉₊:ℕ)+1:ℝ)*ℓ^2 ≤ exp ℓ := by
  have hp : 0 < ℓ := by linarith only [hl]
  have ht : 1000*ℓ^2 ≤ exp (ℓ/4) := by
    rw [← log_le_iff_le_exp (by positivity : 0 < 1000*ℓ^2),
      log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [hl,log_small141 hl,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]
  let a := exp (ℓ/4)
  have ha : 1 ≤ a := one_le_exp_iff.mpr (by positivity)
  have h₁ : ((4*⌈a^3⌉₊:ℕ)+1:ℝ) ≤ 10*a^3 := by
    push_cast
    linarith only [one_le_pow₀ ha (n := 3), Nat.ceil_lt_add_one (show 0 ≤ a^3 by positivity)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg ℓ)
  have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ a^3 by positivity)
  have h₄ : a*a^3 = exp ℓ := by
    rw [←pow_succ']
    unfold a
    rw [←exp_nat_mul]
    push_cast
    ring_nf
  change 100*((4*⌈a^3⌉₊:ℕ)+1:ℝ)*ℓ^2 ≤ exp ℓ
  change 1000*ℓ^2*a^3 ≤ a*a^3 at h₃
  linarith only [h₂,h₃,h₄]

theorem reserve146 {d q k : ℕ} {ℓ : ℝ} (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hq : 0 < q) (hw : (d:ℝ)/q ≤ ℓ-2*log ℓ+log 2+1/10)
    (hk : k = q-4*⌈(exp (ℓ/4))^3⌉₊) :
    2 ≤ k ∧ 4*⌈(exp (ℓ/4))^3⌉₊ ≤ q ∧ (d:ℝ)/((k:ℝ)-1) ≤ ℓ-2*log ℓ+log 2+0.12 := by
  let s : ℕ := 4*⌈(exp (ℓ/4))^3⌉₊
  let u := ℓ-2*log ℓ+log 2+0.12
  have hp : 0 < ℓ := by linarith only [hl]
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hu : u ≤ ℓ := by
    have hlog : 1 ≤ log ℓ :=
      (le_log_iff_exp_le hp).mpr (by linarith only [hl,exp_one_lt_d9])
    unfold u
    linarith only [hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := (div_le_iff₀ hq').mp hw
  have h₂ : exp ℓ ≤ ℓ*q := by
    rw [←hd]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by unfold u at hu; linarith only [hu]) hq'.le)
  have hs : 100*((s:ℝ)+1)*ℓ ≤ q := by
    apply le_of_mul_le_mul_left _ hp
    have hh : 100*((s:ℝ)+1)*ℓ^2 ≤ ℓ*q := (reserve_size146 hl).trans h₂
    linarith only [hh]
  have hsq : s+2 ≤ q := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ ℓ by linarith only [hl])
      (show (0:ℝ) ≤ 100*((s:ℝ)+1) by positivity)
    exact_mod_cast (show (s:ℝ)+2 ≤ q by linarith only [hh,hs,Nat.cast_nonneg (α:=ℝ) s])
  change k = q-s at hk
  have hsk : s ≤ q := by omega
  have h₃ : 2 ≤ k := by omega
  refine ⟨h₃,hsk,?_⟩
  have h₄ : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  rw [div_le_iff₀ h₄,hk,Nat.cast_sub hsk]
  have h₅ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (s:ℝ)+1 by positivity)
  unfold u at h₅
  linarith only [h₁,h₅,hs,hq']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reserve_size146
#print axioms PaperB.Overlap107.reserve146
