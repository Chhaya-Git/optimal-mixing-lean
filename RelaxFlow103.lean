module
public import Flow50

@[expose] public section

/-! The price and redraw estimates require only a bound on the omitted
directions at the tested vertex. Twelve omissions fit into the existing
coupon budget without changing the cutoff or tail probability. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44
open Rare44 Stable50 RootFlow50 Burden50

namespace RelaxFlow103
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ : ℝ}

theorem reserves {d q : ℝ} (hℓ : 10^36 ≤ ℓ) (hd : ℓ^13 ≤ d) (hq : d ≤ q*ℓ) :
    (ℓ^2+12)*ℓ ≤ 3*q/10000 := by
  have hp : 0 < ℓ := by linarith only [hℓ]
  linarith only [Price50.reserves hℓ hd hq, pow_pos hp 3]

variable (hmin : 10^36 ≤ ℓ) (hcard : 0 < Fintype.card C)
    (hthr : (1-1/10^7)*ℓ/2 ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ / Fintype.card C)) ∧
      exp ℓ / Fintype.card C ≤ ℓ)

private lemma numbers {q b r : ℝ} (hl : 1 ≤ ℓ) (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ ℓ)
    (he : (1-1/10^7)*ℓ/2 ≤ q * exp (-r)) (hb : 0 ≤ b) (hh : (q-b)*ℓ ≤ q/1000) :
    q*r + 2 * (q/10000) ≤ b * (r+1/100) ∧
    49/100 * ℓ ≤ b * exp (-(r+1/100)) := by
  have hh' : (q-b)*r ≤ q/1000 ∧ q-b ≤ q/1000 := by
    rcases le_total 0 (q-b) with h|h
    · exact ⟨(mul_le_mul_of_nonneg_left hr' h).trans hh,
        (le_mul_of_one_le_right h hl).trans hh⟩
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg h hr.le).trans (by positivity),
      h.trans (by positivity)⟩
  refine ⟨by linarith only [hh'.1,hh'.2,hq],?_⟩
  have h₁ : 999/1000 * q ≤ b := by linarith only [hh'.2]
  have h₂ : 99/100 ≤ exp (-(1/100)) := by linarith only [add_one_le_exp (-(1/100))]
  rw [neg_add,exp_add,← mul_assoc]
  exact le_trans (show 49/100 * ℓ ≤ (999/1000 * q * exp (-r)) * (99/100) by
      linarith only [he,hl])
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) h₂ (by norm_num)
      (mul_nonneg hb (exp_pos _).le))

section
open Coupon
include hmin hcard hthr

theorem coupon (S : Finset C) (qs : List (Draw C))
    (hl : (qs.length:ℝ) ≤ exp ℓ)
    (hs : (Fintype.card C:ℝ) ≤ S.card + ℓ^2 + 12)
    (hc : charge ℓ qs ≤ (Fintype.card C:ℝ) / 10000) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) := by
  have hpos : 0 < ℓ := by linarith only [hmin]
  let q := (Fintype.card C:ℝ)
  let r := exp ℓ / q
  let b := ((S \ removed qs).card:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hcard
  have hr : q*r = exp ℓ := by change q * (exp ℓ / q) = _; field_simp
  have hd : exp ℓ ≤ q*ℓ := hr.symm.trans_le (mul_le_mul_of_nonneg_left hthr.2 hq.le)
  have h₂ := RelaxFlow103.reserves hmin (Allowance50.wide hmin) hd
  have h₃ : collision qs + ℓ * (removed qs).card ≤ q/10000 :=
    (Burden50.split hpos.le qs).trans hc
  have h₄ : 0 ≤ collision qs := by
    unfold collision
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h₅ : (S.card:ℝ) ≤ b + ((removed qs).card:ℝ) := by
    unfold b
    exact_mod_cast (card_le_card_sdiff_add_card : S.card ≤ (S \ removed qs).card + (removed qs).card)
  have h₆ : (q-b)*ℓ ≤ q/1000 := by
    change q ≤ S.card + ℓ^2 + 12 at hs
    have h₇ : q-b ≤ ℓ^2 + 12 + ((removed qs).card:ℝ) := by linarith only [hs,h₅]
    linarith only [h₂,h₃,h₄,hq,mul_le_mul_of_nonneg_right h₇ hpos.le]
  obtain ⟨hcost,hsize⟩ := numbers (by linarith only [hmin] : 1 ≤ ℓ) hq
    (show 0 < r from div_pos (exp_pos _) hq) hthr.2 hthr.1 (show 0 ≤ b from Nat.cast_nonneg _) h₆
  apply Burden50.window hpos.le qs S (r+1/100) _ hsize
  exact (add_le_add (hl.trans_eq hr.symm) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hpos.le (Nat.cast_nonneg _))).trans h₃)
      (by norm_num : (0:ℝ) ≤ 2))).trans hcost
end

section
open Branch50

include hmin hcard hthr

theorem forecast (s : LState G L) (x v : V)
    (hban : ((univ \ L v).card:ℝ) ≤ ℓ^2) (hdeg : ((G.nb v).card:ℝ) ≤ exp ℓ)
    (hI : (G.nb v \ Shape45.I G v v x).card ≤ 12)
    (hc : ∑ y ∈ Shape45.I G v v x, price ℓ (output s y v) ≤ (Fintype.card C:ℝ)/10000) :
    Forecast50.pair (Stable50.A G L x v) (Stable50.D G L x v) (Stable50.Y G L ℓ v) s ≤
      exp (-ℓ/30) := by
  have room : (Fintype.card C:ℝ) ≤
      (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + ℓ^2 + 12 := by
    have h := Root44.card_rootSet L 0 (A:=Shape45.I G v v x) s v
    simp only [Root44.skips,skip,Nat.not_lt_zero,filter_false,card_empty,add_zero] at h
    have h₁ : (L v).card ≤ (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + 12 :=
      h.trans (Nat.add_le_add_left hI _)
    have h₂ : ((univ \ L v).card:ℝ) + (L v).card = Fintype.card C := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (L v))).trans card_univ
    have h₃ : ((L v).card:ℝ) ≤ (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + (12:ℝ) :=
      by exact_mod_cast h₁
    linarith only [hban,h₂,h₃]
  rw [RootFlow50.product]
  apply coupon hmin hcard hthr _ _ _ room
  · simp only [charge,order,List.map_map,Function.comp_apply,
      ← List.sum_toFinset _ (nodup_toList _),toList_toFinset,eq_output]
    rw [sum_coe_sort (Shape45.I G v v x) (fun y => price ℓ (output s y v))]
    exact hc
  · rw [List.length_map,order,length_toList,card_univ,Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card (fun _ => Shape45.I_mem G :
      Shape45.I G v v x ⊆ G.nb v))).trans hdeg
end

end RelaxFlow103
#print axioms RelaxFlow103.reserves
#print axioms RelaxFlow103.coupon
#print axioms RelaxFlow103.forecast
