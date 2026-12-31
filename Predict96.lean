module
public import Hold96
public import Jensen96
public import Prices96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}


omit [DecidableEq C] in
theorem jensen_draws (qs : List (Coupon.Draw C)) (L : Finset C)
    (hatom : ∀ q ∈ qs, ∀ i, q.p i ≤ 1/2) (hr : 0 < (L.card:ℝ)) :
    (L.card:ℝ) * exp (-(((qs.length:ℝ)+2*Coupon.collision qs)/L.card)) ≤
      ∑ i ∈ L, Coupon.miss qs i := by
  apply Coupon.jensen qs L (Coupon.budget qs) _
    (fun i _ => Coupon.budget_miss qs i fun q hq => hatom q hq i)
  rw [mul_div_cancel₀ _ hr.ne',← Coupon.total_cost]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ L)
  intro i _ _
  unfold Coupon.budget
  apply List.sum_nonneg
  intro z hz
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
  exact add_nonneg (q.pos i) (by positivity)

def loadCost (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) :=
  ∑ y ∈ chosen G blank A Z m x s, 1/(size G blank A s y:ℝ)

/-- Local sufficient conditions for a long predicted list. The two
losses are charged separately to frozen colours and to collisions. -/
theorem predict96 {d ℓ p B H : ℝ} (hl : 100 ≤ ℓ) (hd : d = exp ℓ)
    (hd' : 1 ≤ d/ℓ^2) (hp : 0 < p) (hpal : p+1 ≤ Fintype.card C)
    (hload : d/p ≤ ℓ-2*log ℓ+B) (hB : B ≤ ℓ) (hH : 0 ≤ H)
    (hr : ((G.nb x).card:ℝ) ≤ d) (hi : Independent44.Indep G (G.nb x))
    (hm : 2 ≤ m) (ha : A x = univ)
    (hcount : ((G.nb x ∩ marked G blank A Z m s).card:ℝ) ≤ d/ℓ^2)
    (hcost : loadCost G blank A Z m x s ≤ H*d/ℓ) :
    ℓ*exp (-(B+10+4*(2*H)))/2 ≤ meanSize G blank A Z m x s := by
  let L := possible G blank A Z m x s
  let qs := draws G blank A Z m x s
  have hroom : p-2*d/ℓ^2 ≤ (L.card:ℝ) := by
    have hk := possible_room (Z:=Z) (s:=s) (A:=A) (blank:=blank) hi hm
    have ht : (Fintype.card C:ℝ) ≤ L.card +
        ((G.nb x ∩ marked G blank A Z m s).card:ℝ) + 2 := by exact_mod_cast hk
    rw [mul_div_assoc]
    linarith only [ht,hcount,hpal,hd']
  have hdp : d/p ≤ 2*ℓ := by
    linarith only [hload,hB,log_nonneg (by linarith only [hl] : 1 ≤ ℓ)]
  have hd₀ : 0 < d := hd.symm ▸ exp_pos ℓ
  have hpos := (jensen96_room hl hd₀ hp hdp hroom).1
  have hlen : (qs.length:ℝ) ≤ d := by
    simp only [qs,draws,List.length_map,length_toList]
    exact (Nat.cast_le.mpr (card_le_card chosen_sub)).trans hr
  have he : Coupon.collision qs = loadCost G blank A Z m x s := collision_eq _ _ _ _ _
  have hpay : (qs.length:ℝ) + 2*Coupon.collision qs ≤ d+2*H*d/ℓ := by
    rw [he,mul_assoc (2:ℝ) H d,mul_div_assoc]
    linarith only [hlen,hcost]
  have hh : ∀ q ∈ qs, ∀ i, q.p i ≤ 1/2 :=
    draws_half (J:=chosen G blank A Z m x s) (fun _ hy => (mem_inter.mp hy).2)
  rw [grid_mean ha]
  exact (jensen96 hl hd hp hload hB (by positivity) hroom hpay).trans
    ((jensen_draws qs L hh hpos).trans (le_add_of_nonneg_left zero_le_one))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.jensen_draws
#print axioms PaperB.Redraw93.predict96
