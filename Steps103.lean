module
public import Compare99
public import Coefficient72
public import Density103

@[expose] public section

noncomputable section
namespace Steps103
open Real ScopeH50 PaperB.Penalty87
set_option maxHeartbeats 1600000
variable {n d q N D : ℕ} {ℓ : ℝ}

def steps (N D : ℕ) (ℓ : ℝ) := ⌊(N:ℝ)/(16*D^3*ℓ^10)⌋₊+1

theorem steps_bound (h : Data N D ℓ) (hh : (D:ℝ)^6 ≤ N) :
    (N:ℝ) ≤ 16*(steps N D ℓ:ℝ)*D^3*ℓ^10 ∧
    (steps N D ℓ:ℝ)*D^3*ℓ^10 ≤ N := by
  have hd := h.hd
  have hp := h.hℓ
  have hn := h.hn
  let x := (N:ℝ)/(16*D^3*ℓ^10)
  have hm : 0 < 16*(D:ℝ)^3*ℓ^10 := by positivity
  have hf := (le_div_iff₀ hm).mp (Nat.floor_le (show 0 ≤ x by unfold x;positivity))
  have he := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one x)
  have hl : 2*(D:ℝ)^3*ℓ^10 ≤ N := by
    have ha : 2*(D:ℝ)^4 ≤ D^6 := by
      have hb : 2 ≤ (D:ℝ)^2 := by nlinarith only [h.high,h.hl]
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (D:ℝ)^4 by positivity)]
    have hb : ℓ^10 ≤ (D:ℝ) := (pow_le_pow_right₀ (by linarith only [h.hl]) (by decide : 10 ≤ 13)).trans ((Allowance50.wide h.min).trans_eq h.log)
    linarith only [ha,hh,mul_le_mul_of_nonneg_left hb (show 0 ≤ (D:ℝ)^3 by positivity)]
  change (N:ℝ) ≤ 16*(↑(⌊x⌋₊+1 : ℕ):ℝ)*D^3*ℓ^10 ∧ (↑(⌊x⌋₊+1 : ℕ):ℝ)*D^3*ℓ^10 ≤ N
  push_cast
  constructor <;> linarith only [hf,he,hl,hn]

theorem budget (h : Data N D ℓ) :
    (↑(4*(4*D^2)*(steps N D ℓ-1):ℕ):ℝ) ≤ N*Density103.fraction D ℓ := by
  have hd := h.hd
  have hp := h.hℓ
  have hn := h.hn
  have hm : 0 < 16*(D:ℝ)^3*ℓ^10 := by positivity
  have hf := (le_div_iff₀ hm).mp (Nat.floor_le
    (show 0 ≤ (N:ℝ)/(16*D^3*ℓ^10) by positivity))
  unfold Density103.fraction steps
  rw [Nat.add_sub_cancel]
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hf]

theorem pins (H : ScopeH50.Data n d ℓ) :
    (↑(2*(4*d^2)*(steps n d ℓ-1) : ℕ):ℝ) ≤ n/(2*(d:ℝ)*ℓ^10) := by
  have hd := H.hd
  have hl := H.hℓ
  have hs := budget H
  rw [Density103.fraction,← mul_div_assoc,mul_one] at hs
  rw [le_div_iff₀ (by positivity)] at hs ⊢
  push_cast at hs ⊢
  linarith only [hs]

lemma one (h : Data N D ℓ) (hh : (D:ℝ)^6 ≤ N) :
    ((20 * √(D:ℝ)/(10000*ℓ)+1/10^10)/Allowance50.cutoff N D ℓ)*steps N D ℓ ≤ 1 := by
  have hd := h.hd
  have hl := h.hℓ
  have hn := h.hn
  have hs : ℓ^3 ≤ √(D:ℝ) := by
    rw [Real.le_sqrt (by positivity) hd.le, ← pow_mul]
    exact (pow_le_pow_right₀ (by linarith only [h.hl]) (by decide : 3*2 ≤ 13)).trans
      ((Allowance50.wide h.min).trans_eq h.log)
  have hp' : 1 ≤ √(D:ℝ) := (one_le_pow₀ (by linarith only [h.hl])).trans hs
  have hu : 20 * √(D:ℝ)/(10000*ℓ)+1/10^10 ≤ (D:ℝ)/ℓ^3 := by
    have he : 20 * √(D:ℝ)/(10000*ℓ) ≤ √(D:ℝ)/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h.hl (Real.sqrt_nonneg (D:ℝ)),hp']
    refine le_trans (b:=√(D:ℝ)) (by linarith only [he,hp']) ?_
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hd.le)
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hu (by unfold Allowance50.cutoff; positivity))
      (Nat.cast_nonneg (α:=ℝ) (steps N D ℓ))) ?_
  unfold Allowance50.cutoff
  field_simp
  linarith only [(steps_bound h hh).2]

theorem coef (H : ScopeH50.Data n d (log d)) (hn : (d:ℝ)^6 ≤ n)
    (hq : eligible d (log d) q) :
    Explicit72.coef n q d (log d) (steps n d (log d)) ≤ 10^12*(d:ℝ)^3*(log d)^11 := by
  have hd := H.hd
  have hl := H.hℓ
  have hn' := H.hn
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr <| lt_of_lt_of_le (by decide : 0 < 2) hq.1
  have hj : 0 < (steps n d (log d):ℝ) := by unfold steps; positivity
  have hd' : 1 < d := by exact_mod_cast (show 1 < (d:ℝ) by linarith only [H.high,H.hl])
  have hw := (PaperB.Redraw93.palette95 hd' H.min (q:=q) ⟨hq.1,hq.2.1⟩).1
  have he : (q:ℝ) ≤ d := by
    linarith only [hw,hp,mul_le_mul_of_nonneg_right H.hl hp.le]
  have hr := log_le_log hp he
  have hs : (n:ℝ)*log q/(steps n d (log d):ℝ) ≤ 16*(d:ℝ)^3*(log d)^11 := by
    rw [div_le_iff₀ hj]
    linarith only [mul_le_mul_of_nonneg_left hr hn'.le,
      mul_le_mul_of_nonneg_right (steps_bound H hn).1 hl.le]
  have ho := Steps103.one H hn
  have ht : 1 ≤ (d:ℝ)^3*(log d)^11 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [H.high,H.hl])) (one_le_pow₀ (by linarith only [H.hl]))
  have hlog : 0 ≤ Real.log q := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ q from le_trans (by decide : 1 ≤ 2) hq.1))
  unfold Explicit72.coef
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hs,ht,mul_le_mul_of_nonneg_left ho
    (show 0 ≤ (n:ℝ)*log q/(steps n d (log d):ℝ)+2 by positivity)]


end Steps103

#print axioms Steps103.budget
#print axioms Steps103.pins
#print axioms Steps103.one
#print axioms Steps103.coef
