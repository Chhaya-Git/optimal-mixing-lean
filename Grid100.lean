module
public import Start100
public import RealizeE50
public import PinnedE50
public import GeometryG50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Independent44 PlanE50 RealizeE50 Marked44
set_option maxHeartbeats 1300000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {M m N : ℕ} {ℓ b : ℝ} {P S : Finset V} {x : V} {i : C} {L : V → Finset C}

/-- The grid alone, only for plans whose extra bans are at neighbours
of the mark. The starting test is supplied separately by the redraw. -/
def ambientGrid100 (G : Network V) (C : Type*) [Fintype C] (ℓ b : ℝ)
    (M m N : ℕ) : Prop :=
  ∀ d : Plan G C, d.pins.card ≤ M → d.extra ⊆ G.nb d.mark →
    mass (d.brief m) ≤ (Fintype.card V:ℝ)/200 → ∀ j ≤ N,
    mass (BoundsE50.rare d m (2 / ScalesD50.price (b/ℓ) j)) ≤
      (Fintype.card V:ℝ)/(ScalesD50.r j)^10

/-- The comparison of predicted list lengths uses the local geometry
only. In particular no upper bound on the load d/q enters here. -/
private theorem score100 {d : Plan G C} {s : space d L}
    (hu : GeometryG50.unicyclic G) (h : Matches d s) (m : ℕ)
    {v : V} (hv : v ∉ d.pins) :
    d.score m v ≤ DeviationD50.forecast m d.mark v s + 5 := by
  have ht := sum_le_sum (s:=univ) fun i _ => ProductE50.point h m hv i
  rw [sum_add_distrib,sum_Xm] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have he : (∑ i, ind (i ∈ ProductE50.removed d v)) = ((ProductE50.removed d v).card:ℝ) := by
    simpa [mass] using mass_eq_card (fun i => i ∈ ProductE50.removed d v)
  rw [he]
  have hball := Inherit45.ball_bound (Column50.induced G d.pins).1 v (hu v)
  have h₁ := (Shape45.cost_unicyclic (cut d) v v d.mark hball).2
  have h₂ : (ProductE50.removed d v).card ≤ 5 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans h₁) 1)
  exact_mod_cast h₂

theorem transfer_grid100 (hu : GeometryG50.unicyclic G) (hm : m ≤ Fintype.card C)
    (hgrid : ambientGrid100 G C ℓ b M m N) (hP : P.card ≤ M)
    (hS : S ⊆ G.nb x) (h : TransferE50.realizes G L P x S i) :
    GridD50.grid (Free45.cut G P) L ℓ b m N x := by
  intro s hs j hj
  obtain ⟨σ,he⟩ := h s
  let d : Plan G C := ⟨σ,P,x,S,i⟩
  have hbrief : mass (d.brief m) ≤ (Fintype.card V:ℝ)/200 :=
    (BoundsE50.count he hm).symm.le.trans hs
  refine le_trans ?_ (hgrid d hP hS hbrief j hj)
  apply mass_mono
  intro v hv
  have hb := (RealizeE50.brief he hm v).mp hv.1
  exact ⟨hb,lt_of_le_of_lt (score100 hu he m hb.1) (add_lt_add_left hv.2 _)⟩

/-- Ordinary conditional law with the previously processed bans. -/
theorem grid100 (hu : GeometryG50.unicyclic G) (hm : m ≤ Fintype.card C)
    (hgrid : ambientGrid100 G C ℓ b M m N) (W : Finset V) (x : V)
    (i : G.State C) (Y : Finset V) (hY : Y ⊆ G.nb x \ W) (hW : (W.erase x).card ≤ M) :
    GridD50.grid (Free45.cut G (W.erase x)) (Free45.lists G W x i Y) ℓ b m N x :=
  transfer_grid100 hu hm hgrid hW (hY.trans sdiff_subset) (PinnedE50.ordinary G W x i Y hY)

/-- Every marked move admits the same transfer, with the target banned
at the free neighbours of the mark. -/
theorem marked_grid100 (hu : GeometryG50.unicyclic G) (hm : m ≤ Fintype.card C)
    (hgrid : ambientGrid100 G C ℓ b M m N) (U : Finset V)
    (i : G.State C) (hU : Uᶜ.card ≤ M) :
    ApplyD50.grids (Pins50.free G U) (Pins50.lists G U i) ℓ b m N :=
  fun x a => transfer_grid100 hu hm hgrid hU (Pins50.sub G U x)
    (PinnedE50.marked G U x i a)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.ambientGrid100
#print axioms PaperB.Redraw93.transfer_grid100
#print axioms PaperB.Redraw93.grid100
#print axioms PaperB.Redraw93.marked_grid100
