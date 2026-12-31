module
public import RareS50

@[expose] public section

/-! A neighbour experiment avoiding the mark, with no regularity
condition on the root. Short neighbours may draw arbitrarily. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace RowS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

def bad (P ℓ : ℝ) (s : LState G L) (y : V) :=
  exp ℓ / (2*ℓ^3) < (((G.nb y).filter (Long50.small P ℓ s)).card:ℝ)

def Q (G : Network V) (L : V → Finset C) (x y : V) :=
  experiment (G:=G) L (Shape45.S G y y x) 0

lemma cut (hℓ : 0 < ℓ) (hr : cap P ≤ R) (s : LState G L) (y : V)
    (hy : Long50.small R ℓ s y) : ((act L s y).card:ℝ) ≤ level P ℓ := by
  rw [Long50.small,div_lt_div_iff₀ hℓ (Rates49.size s y)] at hy
  rw [level,le_div_iff₀ (by positivity)]
  unfold cap at hr
  linarith only [hy,mul_le_mul_of_nonneg_right hr (Rates49.size s y).le,hℓ]

theorem row (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (s : LState G L) (x y : V) (hk : ¬bad P ℓ s y) :
    (Q G L x y).hit (fun t => Long50.small R ℓ t y) s ≤ 1/ℓ^8 := by
  let S := Shape45.S G y y x
  let A := S.filter (fun z => ¬Long50.small P ℓ s z)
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
    let T := (G.nb y).filter (Long50.small P ℓ s)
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
    rw [bad,not_lt] at hk
    have h3 : (T.card:ℝ) ≤ exp ℓ/ℓ^3 / 2 := by rw [div_div,mul_comm (ℓ^3)]; exact hk
    linarith only [h1,h2,h3]
  have hc' : 2 * cap P ≤ ℓ := by unfold cap at *; refine le_trans ?_ hc; gcongr
  refine le_trans (b:=(experiment (G:=G) L S 0).hit
    (fun t => ((act L t y).card:ℝ) ≤ level P ℓ) s) ?_ ?_
  · refine Copy50.mono _ (fun t => ?_) _
    by_cases h : Long50.small R ℓ t y
    · rw [ind_pos h,ind_pos (cut H.pos hr t y h)]
    rw [ind_neg h]
    exact ind_nonneg _
  change expect (experiment (G:=G) L S 0) _ s ≤ _
  rw [← he,Split45.split_expect L 0 hI hd]
  refine Forecast45.supp_avg _ ((experiment L D 0).nonneg s)
    ((experiment L D 0).stochastic s) (fun t ht => ?_)
  refine (RareS50.short_root H hP hc' hA hy' t cnt ?_).trans
    (RareS50.power H.min (hP.trans hpr) hc hr)
  intro z hz
  rw [act_congr L hi (hs hz) (fun w hw => (Root44.support L 0 hD ht).1 w
    (fun e => hw (mem_sdiff.mp e).1))]
  exact le_of_not_gt (mem_filter.mp hz).2

end RowS50
#print axioms RowS50.row
