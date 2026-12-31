module
public import Burden50

@[expose] public section

/-! A collision price at most q/10000 leaves enough room for the
degree, the permanent bans, four omissions and the large atoms. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Coupon Frame45
namespace Price50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K d q b r : ℝ}

lemma reserves (hℓ : 10^36 ≤ ℓ) (hd : ℓ^13 ≤ d) (hq : d ≤ q*ℓ) :
    (ℓ^2+4)*ℓ ≤ q/10000 := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 : 50000 ≤ ℓ^9 := by linarith [le_self_pow₀ h1 (by decide : 9 ≠ 0)]
  have h3 : 1 ≤ ℓ^2 := one_le_pow₀ h1
  apply le_of_mul_le_mul_right _ (by linarith : 0 < ℓ)
  linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ℓ^2),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ℓ^4),hd,hq]

lemma numbers (hl : 1 ≤ ℓ) (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ ℓ)
    (he : ℓ/2 ≤ q * exp (-r)) (hb : 0 ≤ b) (hh : (q-b)*ℓ ≤ q/1000) :
    q*r + 2 * (q/10000) ≤ b * (r+1/100) ∧
    49/100 * ℓ ≤ b * exp (-(r+1/100)) := by
  have hh' : (q-b)*r ≤ q/1000 ∧ q-b ≤ q/1000 := by
    rcases le_total 0 (q-b) with h|h
    · exact ⟨(mul_le_mul_of_nonneg_left hr' h).trans hh,
        (le_mul_of_one_le_right h hl).trans hh⟩
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg h hr.le).trans (by positivity),
      h.trans (by positivity)⟩
  refine ⟨by linarith [hh'.1, hh'.2],?_⟩
  have h1 : 999/1000 * q ≤ b := by linarith [hh'.2]
  have h2 : 99/100 ≤ exp (-(1/100)) := by linarith [Real.add_one_le_exp (-(1/100))]
  rw [neg_add,exp_add,← mul_assoc]
  exact le_trans (show 49/100 * ℓ ≤ (999/1000 * q * exp (-r)) * (99/100) by linarith only [he,hl])
    (mul_le_mul (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) h2 (by norm_num)
      (mul_nonneg hb (exp_pos _).le))

theorem forecast (H : Frame G L ℓ K) (S : Finset C) (qs : List (Draw C))
    (hl : (qs.length:ℝ) ≤ exp ℓ)
    (hs : (Fintype.card C:ℝ) ≤ S.card + ℓ^2 + 4)
    (hc : Burden50.charge ℓ qs ≤ (Fintype.card C:ℝ) / 10000) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) := by
  let q := (Fintype.card C:ℝ)
  let r := ratio (Fintype.card C) ℓ
  let b := ((S \ Burden50.removed qs).card:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr H.hq
  have hr : q*r = exp ℓ := by change q * (exp ℓ / q) = _; field_simp
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have W := H.window 0
  have hp := Slack44.q_exp_ge W.hB W.hlarge rfl W.hr W.hr0 W.hthr W.hrℓ
  have hd : exp ℓ ≤ q*ℓ := hr.symm.trans_le (mul_le_mul_of_nonneg_left W.hrℓ hq.le)
  have h2 := reserves H.min (Allowance50.wide H.min) hd
  have h3 := (Burden50.split H.pos.le qs).trans hc
  have h4 : 0 ≤ collision qs := by
    unfold collision
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h5 : (S.card:ℝ) ≤ b + ((Burden50.removed qs).card:ℝ) := by
    unfold b
    exact_mod_cast (card_le_card_sdiff_add_card : S.card ≤ (S \ Burden50.removed qs).card + (Burden50.removed qs).card)
  have h6 : (q-b)*ℓ ≤ q/1000 := by
    change q ≤ S.card + ℓ^2 + 4 at hs
    have h7 : q-b ≤ ℓ^2 + 4 + ((Burden50.removed qs).card:ℝ) := by linarith only [hs,h5]
    change collision qs + ℓ * (Burden50.removed qs).card ≤ q/10000 at h3
    linarith only [h2,h3,h4,hq,mul_le_mul_of_nonneg_right h7 H.pos.le]
  obtain ⟨hcost,hsize⟩ := numbers h1 hq W.hr0 W.hrℓ hp (show 0 ≤ b from Nat.cast_nonneg _) h6
  apply Burden50.window H.pos.le qs S (r+1/100) _ hsize
  exact (add_le_add (hl.trans_eq hr.symm) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg H.pos.le (Nat.cast_nonneg _))).trans h3)
      (by norm_num : (0:ℝ) ≤ 2))).trans hcost

end Price50
#print axioms Price50.forecast
