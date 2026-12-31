module
public import Extra104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Rare44 EnsembleY50
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {d : ℕ} {ℓ K : ℝ}

/-- The four additional graph conditions have a joint cost of order
d⁴/n on the residual and lower-cut event. -/
theorem extra_prob104 (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6 ≤ Fintype.card V)
    (g : Explicit72.Giant (scale104 K) ℓ) :
    uniform d (fun G : Network V => Centred45.residual G (exp ℓ) ∧
      CutsC50.Lower G ℓ 1024 ∧ ¬extra104 G K ℓ) ≤ 10^10*(d:ℝ)^4/Fintype.card V := by
  let A := fun G : Network V => Centred45.residual G (exp ℓ) ∧ ¬UpperX50.Upper G ℓ 1024
  let B := fun G : Network V => ¬Join66.Spatial G ℓ 140000
    (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ)
  let C := fun G : Network V => CutsC50.Lower G ℓ 1024 ∧ ¬missing104 G K ℓ
  let D := fun G : Network V => (Fintype.card V:ℝ)/exp ℓ < mass (RegularB50.triangle G)
  have hu := (UpperX50.probability H).trans (add_le_add le_rfl (Error73.Price.byRow H))
  have hl := (UnionH50.two (Q:=fun G => A G ∨ B G) d (fun _ h => h)).trans
    (add_le_add hu (spatial_small102 H hm hn))
  have hf := (missing_prob104 H g).trans (Error73.Price.bySize H)
  have ht := GeometryG50.triangles H (div_pos H.hn (exp_pos ℓ))
  have hr := (UnionH50.two (Q:=fun G => C G ∨ D G) d (fun _ h => h)).trans
    (add_le_add hf ht)
  refine (UnionH50.two d ?_).trans ((add_le_add hl hr).trans ?_)
  · rintro G ⟨hs,hc,he⟩
    rcases not_and_or.mp he with ha|he
    · exact Or.inl (Or.inl ⟨hs,ha⟩)
    rcases not_and_or.mp he with hb|he
    · exact Or.inl (Or.inr hb)
    rcases not_and_or.mp he with hm|ht
    · exact Or.inr (Or.inl ⟨hc,hm⟩)
    exact Or.inr (Or.inr (not_le.mp ht))
  have hd := H.hd
  have hn' := H.hn
  unfold SizeG50.cost EdgesG50.scale
  rw [H.log]
  norm_num
  field_simp
  linarith only [Error73.Price.hp H]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.extra_prob104
