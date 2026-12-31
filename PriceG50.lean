module
public import CouponG50

@[expose] public section

/-! Condition on the draws at singleton sites and use the price
bound for all other sites in the independent experiment. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace PriceG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open MomentG50 RowsG50

theorem row (H : Frame G L ℓ K) (hB : 0 ≤ B) (hr : cap (B+1) ≤ P)
    (hc : 2 * cap P ≤ ℓ) (s : LState G L) (x y : V) (hk : RowsG50.good B ℓ s y) :
    (Q G L x y).hit (fun t => Long50.small P ℓ t y) s ≤ 1/ℓ^20 := by
  let S := Shape45.S G y y x
  let A := S.filter (fun z => ¬MomentG50.single s z)
  let D := S \ A
  have hs : A ⊆ S := filter_subset _ _
  have hi : Indep G S := Shape45.S_indep G y y x
  have he : A ∪ D = S := union_sdiff_of_subset hs
  have hd : Disjoint A D := disjoint_sdiff_self_right
  have hI : Indep G (A ∪ D) := he.symm ▸ hi
  have hA : Indep G A := Split45.indep_mono hi hs
  have hD : Indep G D := Split45.indep_mono hI subset_union_right
  have hy' : A ⊆ G.nb y := hs.trans (Shape45.S_sub G y y x)
  have cnt : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3 := by
    let T := (G.nb y).filter (MomentG50.single s)
    have sub : G.nb y \ A ⊆ (G.nb y \ S) ∪ T := by
      intro z hz
      obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
      by_cases h : z ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,of_not_not fun e =>
          ha (mem_filter.mpr ⟨h,e⟩)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    have h1 : ((G.nb y \ A).card:ℝ) ≤ 4 + (T.card:ℝ) := by
      exact_mod_cast ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right (Shape45.cost_unicyclic G y y x (H.ball y)).2 _)
    have h2 : 6 ≤ exp ℓ/ℓ^3 := by
      have hp := H.pos
      rw [le_div_iff₀ (by positivity)]
      linarith only [MarginU50.power H.min (by decide : 3 ≤ 100),show 0 ≤ ℓ^3 by positivity]
    have hm := hk.1
    simp only [RowsG50.singleton,excess,not_lt,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hm
    have h3 : (T.card:ℝ) ≤ exp ℓ/ℓ^3 / 2 := by rw [div_div,mul_comm (ℓ^3)]; exact hm
    linarith only [h1,h2,h3]
  refine le_trans (b:=(experiment (G:=G) L S 0).hit
    (fun t => ((act L t y).card:ℝ) ≤ level (B+1) ℓ) s) ?_ ?_
  · refine Copy50.mono _ (fun t => ?_) _
    by_cases h : Long50.small P ℓ t y
    · rw [ind_pos h,ind_pos (cut H.pos hr t y h)]
    rw [ind_neg h]
    exact ind_nonneg _
  change expect (experiment (G:=G) L S 0) _ s ≤ _
  rw [← he,Split45.split_expect L 0 hI hd]
  refine Forecast45.supp_avg _ ((experiment L D 0).nonneg s)
    ((experiment L D 0).stochastic s) (fun t ht => ?_)
  have hP : 1 ≤ P := by
    unfold cap at hr
    linarith only [hr,hB,Real.add_one_le_exp (4*(B+1))]
  have eq (z : V) (hz : z ∈ A) : act L t z = act L s z :=
    act_congr L hi (hs hz) (fun w hw => (Root44.support L 0 hD ht).1 w
      (fun e => hw (mem_sdiff.mp e).1))
  refine (CouponG50.short_root H (by linarith : 1 ≤ B+1) hA hy' t cnt ?_ ?_).trans
    (CouponG50.power H.min hP hc hr)
  · intro z hz
    rw [eq z hz]
    have hp : 1 < (act L s z).card := lt_of_not_ge (mem_filter.mp hz).2
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  refine le_trans (b:=∑ z ∈ A, price s z) ?_ ((sum_le_sum_of_subset_of_nonneg
    hy' (fun z _ _ => (MomentG50.bounds s z).1.le)).trans (le_of_not_gt hk.2))
  exact (sum_congr rfl fun z hz => by rw [price,price,eq z hz]).le

end PriceG50
#print axioms PriceG50.row
