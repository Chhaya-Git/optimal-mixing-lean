module
public import Base104
public import Test104
public import Frame104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Independent44 PlanE50 RealizeE50 Marked44
set_option maxHeartbeats 1300000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {M m N : ℕ} {ℓ b : ℝ} {P S : Finset V} {x : V} {i : C} {L : V → Finset C}

/-- The comparison of predicted list lengths uses the local geometry
only. In particular no upper bound on the load d/q enters here. -/
private theorem score104 {d : Plan G C} {s : space d L}
    (hu : BandSimple103.good G) (h : Matches d s) (m : ℕ)
    {v : V} (hv : v ∉ d.pins) :
    d.score m v ≤ DeviationD50.forecast m d.mark v s + 5 := by
  have ht := sum_le_sum (s:=univ) fun i _ => ProductE50.point h m hv i
  rw [sum_add_distrib,sum_Xm] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have he : (∑ i, ind (i ∈ ProductE50.removed d v)) = ((ProductE50.removed d v).card:ℝ) := by
    simpa [mass] using mass_eq_card (fun i => i ∈ ProductE50.removed d v)
  rw [he]
  have hsimple := BandSimple103.sub (Column50.induced G d.pins).1 hu.1
  have h₁ := BandSimple103.cost (cut d) v v d.mark hsimple
  have h₂ : (ProductE50.removed d v).card ≤ 5 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans h₁) 1)
  exact_mod_cast h₂



open TransferE50 BoundsE50
variable {k₀ : ℕ} {p : ℝ}

theorem transfer104_fixed (D : Bounds G C p ℓ b M k₀ m N)
    (hu : BandSimple103.good G)
    (hP : P.card ≤ M) (hS : S ⊆ G.nb x)
    (h : realizes G L P x S i) :
    InitialD50.fixed (Free45.cut G P) L ℓ p k₀ m x := by
  refine ⟨D.margin,D.order,D.lower,?_,?_⟩
  · intro s
    obtain ⟨σ,he⟩ := h s
    exact BoundsE50.short (G:=G) (L:=L) (m:=k₀) (p:=p)
      (d:=⟨σ,P,x,S,i⟩) (s:=s) he D.palette D.poor
  intro s hs
  obtain ⟨σ,he⟩ := h s
  let d : Plan G C := ⟨σ,P,x,S,i⟩
  have hm : mass (d.brief k₀) ≤ p*Fintype.card V := (BoundsE50.count he D.palette).symm.le.trans hs
  refine le_trans ?_ (D.fixed d hP hS hm)
  apply mass_mono
  intro v hv
  have hb := (RealizeE50.brief he D.palette v).mp hv.1
  exact ⟨hb,lt_of_le_of_lt (score104 hu he k₀ hb.1) (add_lt_add_left hv.2 _)⟩

theorem marked104_fixed (D : Bounds G C p ℓ b M k₀ m N)
    (hu : BandSimple103.good G) (U : Finset V) (σ : G.State C) (hU : Uᶜ.card ≤ M) :
    FixedD50.all (Pins50.free G U) (Pins50.lists G U σ) ℓ p k₀ m :=
  fun x a => transfer104_fixed D hu hU (Pins50.sub G U x) (PinnedE50.marked G U x σ a)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.transfer104_fixed
#print axioms PaperB.Redraw93.marked104_fixed
