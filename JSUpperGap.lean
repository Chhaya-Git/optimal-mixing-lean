module
public import JSUpperBase

@[expose] public section

/-!
In the upper part of the smaller-palette regime the simultaneous-covering
cost is separated from the entropy gain by a linear margin in log d.
The previous near-diagonal argument is therefore unnecessary.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 2000000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

structure UpperScale (d q : ℕ) (ℓ r : ℝ) : Prop extends WideScale d q ℓ r where
  loghi' : 99/100*ℓ ≤ log (q:ℝ)
  mass : (q:ℝ)*exp (-r) ≤ 47/100*ℓ

theorem upperScale (hl : 10^36 ≤ log (d:ℝ)) (h : upperZone150 d q) :
    UpperScale d q (log (d:ℝ)+10) ((d:ℝ)/q) := by
  let ℓ := log (d:ℝ)
  let r := (d:ℝ)/q
  let L := ℓ - 2*log ℓ + log 2
  obtain ⟨h₁,_,h₃⟩ := band_rate108 (r:=L) hl (by unfold L; rw [sub_self,abs_zero]; norm_num)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := h.1.1; omega)
  have hb : L+1/10 ≤ r :=
    (le_div_iff₀' hq).mpr ((le_div_iff₀ (by linarith only [h₁,hl] : 0 < L+1/10)).mp h.1.2)
  have he : (d:ℝ) = r*q := (div_mul_cancel₀ _ hq.ne').symm
  have hr : 1 ≤ r := by linarith only [h₁,hl,hb]
  have hu : r ≤ ℓ+10 := h.2.le
  have hp : 0 < r := by linarith only [hr]
  have hd : 0 < (d:ℝ) := he.symm ▸ mul_pos hp hq
  have hlog : ℓ = log r + log q := by rw [←log_mul hp.ne' hq.ne',←he]
  have hrlog : log r ≤ 1 + ℓ/1000 := by
    have h2 : r ≤ 2*ℓ := by linarith only [hu,hl]
    have ht := log_le_log hp h2
    rw [log_mul (by norm_num) (by linarith only [hl] : ℓ ≠ 0)] at ht
    linarith only [ht,h₃,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlow : 99/100*(ℓ+10) ≤ log (q:ℝ) := by linarith only [hrlog,hlog,hl]
  have hm : (q:ℝ)*exp (-r) ≤ 47/100*ℓ :=
    left_mass140 hl ((exp_log hd).trans he) (by linarith only [h₁,hb])
      (by linarith only [hb])
  have hbig : (100:ℝ)^8 ≤ q := by
    rw [←log_le_log_iff (by norm_num) hq,log_pow]
    push_cast
    linarith only [hl,hlow,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  refine ⟨⟨by linarith only [hl],hbig,by linarith only [h₁,hb,hl],he,hu,
    by linarith only [hlow,hl],by linarith only [hlog,log_nonneg hr],
    by linarith only [hm,hl]⟩,hlow,by linarith only [hm]⟩

private theorem upper_edge {q r ℓ : ℝ} (hq : 100 ≤ q) (hr : 0 < r) (hr' : r ≤ ℓ) :
    -(51/100)*ℓ ≤ r*q/2 * log (1-1/q) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hq₂ : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq₀).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq₂)
  have hi : (1-1/q)⁻¹-1 = 1/(q-1) := by field_simp; ring
  rw [log_inv,hi] at h
  have hh : r*q/2 * (1/(q-1)) ≤ 51/100*r := by
    rw [←mul_div_assoc,div_le_iff₀ hq₁]
    linarith only [mul_le_mul_of_nonneg_left hq hr.le,hr]
  linarith only [hh,hr',mul_le_mul_of_nonneg_left h (show 0 ≤ r*q/2 by positivity)]

theorem UpperScale.margin (H : UpperScale d q ℓ r) :
    ℓ/200 ≤ Draw84.rate d q := by
  have W := H.toWideScale
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [W.dp,H.many])
  have hrate := upper_edge (show (100:ℝ) ≤ q by linarith only [H.many])
    (by linarith only [H.low]) H.high
  rw [←H.eqn] at hrate
  have hr : 8000 ≤ r := by
    by_contra! hs
    have hh := log_le_log (mul_pos W.qp (exp_pos (-r))) H.mass
    rw [log_mul W.qp.ne' (exp_pos _).ne',log_exp] at hh
    linarith only [hh,log_le_sub_one_of_pos (show 0 < 47/100*ℓ by linarith only [H.big]),
      H.loghi',H.big,hs]
  have hcoupon := left_coupon140 (d:=d) (Q:=q-1) (r:=r) (by omega) (by omega)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,sub_add_cancel,H.eqn]) hr
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hcoupon
  unfold Draw84.rate
  linarith only [H.loghi',hrate,hcoupon,H.mass,exp_pos (-r),H.big]

theorem UpperScale.gap (H : UpperScale d q ℓ r) (B : Balanced x) :
    (d:ℝ)*q/(2*((q:ℝ)-1)^2) + (q:ℝ)*exp (-r) - (log q - 2/√q) + errS q r ≤ -1/100 := by
  have W := H.toWideScale
  have hp := W.qp
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  have he : errS q r ≤ 1 := by
    apply W.err.trans
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    exact (local_small (C:=10000) B H.big (by linarith only [H.big]) H.loglo).trans
      (Real.rpow_le_self_of_one_le hq (by norm_num))
  have ht : 1/(q:ℝ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [H.many])
  have hr : 0 < r := by linarith only [H.low]
  have hs : 2/√q ≤ 2 := (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hq))
  linarith only [W.tangent,H.mass,H.loghi',H.high,H.big,he,hs,
    mul_le_mul_of_nonneg_left ht hr.le]

theorem Profile.upperFlat (D : Profile x P) (H : UpperScale d q ℓ r)
    (hk : Covers d q) (hc : 2*Draw84.rate d q ≤ phi x P) : dev x = 0 := by
  obtain ⟨σ,P',D',ha,hp⟩ := D.align
  have W := H.toWideScale
  have hs : 0 ≤ Draw84.rate d q := by linarith only [H.margin,H.big]
  have h := D'.cost (ℓ:=0) (ε:=-1) (by linarith only [H.many])
    (by linarith only [H.loglo,H.big]) (by have := W.qp; positivity)
    (H.gap D.bal) (by rw [hp]; exact hc)
    (D'.coarse108_wide W (fun i hi => (ha.diagonal i).mp hi) hs (hk D' ha))
  rw [dev_permute,zero_mul,zero_add] at h
  exact le_antisymm (by linarith only [h,show 0 ≤ (tinyCount (permuteCols x σ):ℝ)/q by positivity])
    (dev_nn x)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.upperScale
#print axioms PaperB.Overlap107.UpperScale.margin
#print axioms PaperB.Overlap107.UpperScale.gap
#print axioms PaperB.Overlap107.Profile.upperFlat
