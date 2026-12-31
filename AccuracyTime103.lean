module
public import Main73
public import RateBound103

@[expose] public section

/-! Convert the warm-up and the gap estimate to a single real-valued
time threshold. The extra five steps pay for both roundings. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
variable {n q t : ℕ} {η : ℝ}

lemma warm_log103 (H : ScopeH50.Data n d ℓ) (hsize : (d:ℝ)^6 ≤ n)
    (hq₀ : 2 ≤ q) (hqd : q ≤ d) :
    log (n*log q/log (1+1/2)) ≤ 2*log n := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq' : (q:ℝ) ≤ d := by exact_mod_cast hqd
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hgraph := (pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans hsize
  have hn := H.hn
  have hl := log_pos (show 1 < (q:ℝ) by exact_mod_cast (show 1 < q by omega))
  have hc : 1/3 ≤ log (1+1/2) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1+1/2)⁻¹)
    rw [log_inv] at hh
    norm_num at hh
    linarith only [hh]
  have hc' : 0 < log (1+1/2) := by linarith only [hc]
  have h₁ : 3*log q ≤ (n:ℝ) := by
    linarith only [log_le_sub_one_of_pos hq,hq',hgraph,
      mul_le_mul_of_nonneg_right (show 6 ≤ (d:ℝ) by linarith [H.high,H.min]) H.hd.le]
  have h₂ : n*log q/log (1+1/2) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hc',sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,mul_le_mul_of_nonneg_left hc hn.le]) hn.le
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h₂

theorem time103 (H : ScopeH50.Data n d ℓ) (hsize : (d:ℝ)^6 ≤ n)
    (hq₀ : 2 ≤ q) (hqd : q ≤ d) (he : 0 < η) (he' : η ≤ 1)
    (ht : 10^14*(d:ℝ)^3*ℓ^11*n*log n + 2*10^10*n*log (1/η) ≤ (t:ℝ)) :
    ∃ k j : ℕ, 10^12*(d:ℝ)^3*ℓ^11*n*log (n*log q/log (1+1/2)) ≤ (k:ℝ) ∧
      2*10^10*n*log (1/η) ≤ (j:ℝ) ∧ 4*k+j ≤ t := by
  have hℓ : 1 ≤ ℓ := by linarith only [H.min]
  have hd := hℓ.trans H.high
  have hn := hd.trans H.order
  have hl : 1 ≤ log n := (le_log_iff_exp_le H.hn).mpr (by
    linarith only [H.min,H.high,H.order,exp_one_lt_d9])
  have h₀ : 1 ≤ (d:ℝ)^3*ℓ^11*n*log n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hd) (one_le_pow₀ hℓ)) hn) hl
  have h₁ : 0 ≤ 2*10^12*(d:ℝ)^3*ℓ^11*n*log n := by linarith only [h₀]
  have h₂ : 0 ≤ 2*10^10*(n:ℝ)*log (1/η) :=
    mul_nonneg (by positivity) (log_nonneg ((one_le_div he).mpr he'))
  refine ⟨⌈2*10^12*(d:ℝ)^3*ℓ^11*n*log n⌉₊,⌈2*10^10*n*log (1/η)⌉₊,?_,Nat.le_ceil _,?_⟩
  · apply le_trans _ (Nat.le_ceil _)
    linarith only [mul_le_mul_of_nonneg_left (warm_log103 H hsize hq₀ hqd)
      (show 0 ≤ 10^12*(d:ℝ)^3*ℓ^11*n by positivity)]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have hk := Nat.ceil_lt_add_one h₁
  have hj := Nat.ceil_lt_add_one h₂
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hk.le (by norm_num)) hj.le) ?_
  linarith only [h₀,ht]

#print axioms PaperB.Network.warm_log103
#print axioms PaperB.Network.time103
end PaperB.Network
