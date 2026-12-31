module
public import Price50

@[expose] public section

/-! Combine the exact product law with the price test on a
radius-two ball, allowing the four directions omitted by Shape45. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45
open Branch50 Burden50
namespace RootFlow50
set_option maxHeartbeats 2200000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K : ℝ}

def output (s : LState G L) (y v : V) : Coupon.Draw C :=
  let Q := experiment (G:=G) L (Shape45.Y G v y) 0
  Mixture50.mix (Q.P s) (Q.nonneg s) (Q.stochastic s) (fun t => draw t y)

def group (G : Network V) (x v : V) (j : ↥(Shape45.I G v v x)) :=
  Shape45.Y G v j.1

lemma prob (s : LState G L) (y v : V) (i : C) :
    (output s y v).p i = Draw44.expect (experiment L (Shape45.Y G v y) 0)
      (fun t => (draw t y).p i) s := rfl

lemma eq_output (s : LState G L) (x v : V) (j : ↥(Shape45.I G v v x)) :
    averaged (group G x v) s j = output s j v := by
  have he : (averaged (group G x v) s j).p = (output s j v).p :=
    funext fun i => (Branch50.atom (group G x v) s j i).trans (prob s j v i).symm
  generalize averaged (group G x v) s j = a at *
  generalize output s j v = b at *
  cases a; cases b
  cases he
  rfl

lemma room (H : Frame G L ℓ K) (s : LState G L) (x v : V) :
    (Fintype.card C:ℝ) ≤ (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + ℓ^2 + 4 := by
  have h := Root44.card_rootSet L 0 (A:=Shape45.I G v v x) s v
  simp only [Root44.skips,skip,Nat.not_lt_zero,filter_false,card_empty,add_zero] at h
  have h1 : (L v).card ≤ (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + 4 :=
    h.trans (Nat.add_le_add_left (Shape45.cost_unicyclic G v v x (H.ball v)).1 _)
  have h2 : (Fintype.card C : ℝ) ≤ ((univ \ L v).card:ℝ) +
      ((Root44.rootSet L 0 (Shape45.I G v v x) s v).card:ℝ) + 4 := by
    have := card_sdiff_add_card_eq_card (subset_univ (L v))
    rw [card_univ] at this
    exact_mod_cast (show Fintype.card C ≤ (univ \ L v).card +
      (Root44.rootSet L 0 (Shape45.I G v v x) s v).card + 4 by omega)
  linarith only [H.bans v,h2]

lemma product (ℓ : ℝ) (s : LState G L) (x v : V) :
    Forecast50.pair (Stable50.A G L x v) (Stable50.D G L x v) (Stable50.Y G L ℓ v) s =
      Coupon.run (Coupon.small (30/100 * ℓ))
        ((order (Shape45.I G v v x)).map (averaged (group G x v) s))
        (Root44.rootSet L 0 (Shape45.I G v v x) s v) := by
  have he : Shape45.U G v v x = univ.biUnion (group G x v) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨⟨j,hj⟩,mem_univ _,hy⟩
    · intro h
      obtain ⟨j,_,hy⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j.1,j.2,hy⟩
  obtain ⟨hu,hd,hj,ho⟩ := Shape45.branch_data G (g:=v) (p:=v) (x:=x) (Subset.rfl)
  unfold Forecast50.pair Stable50.D
  rw [he]
  exact Branch50.branches (group G x v) s (Shape45.I_indep G v v x)
    (fun _ => Shape45.I_mem G) hu hd (fun j => (hj j).2) (fun y hy => (ho y hy).2.1) ℓ

theorem forecast (H : Frame G L ℓ K) (s : LState G L) (x v : V)
    (hc : ∑ y ∈ Shape45.I G v v x, price ℓ (output s y v) ≤ (Fintype.card C:ℝ)/10000) :
    Forecast50.pair (Stable50.A G L x v) (Stable50.D G L x v) (Stable50.Y G L ℓ v) s ≤
      exp (-ℓ/30) := by
  rw [product]
  apply Price50.forecast H _ _ _ (room H s x v)
  · simp only [charge,order,List.map_map,Function.comp_apply,
      ← List.sum_toFinset _ (nodup_toList _),toList_toFinset,eq_output]
    rw [sum_coe_sort (Shape45.I G v v x) (fun y => price ℓ (output s y v))]
    exact hc
  · rw [List.length_map,order,length_toList,card_univ,Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card (fun _ => Shape45.I_mem G :
      Shape45.I G v v x ⊆ G.nb v))).trans (H.deg v)

end RootFlow50
#print axioms RootFlow50.product
#print axioms RootFlow50.forecast
