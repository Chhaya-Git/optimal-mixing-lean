module
public import Main137

@[expose] public section

/-! Existence of proper colourings above the degree, and monotonicity
under adding colours. -/
noncomputable section
namespace PaperB.Overlap107
variable {V C : Type} {G : Network V}

theorem enlarge139 {q q' : ℕ} (h : Nonempty (G.State (Fin q))) (hle : q ≤ q') :
    Nonempty (G.State (Fin q')) := by
  obtain ⟨s⟩ := h
  let e := Fin.castLEEmb hle
  exact ⟨⟨e ∘ s.val,fun x y hy hxy => s.property x y hy (e.injective hxy)⟩⟩

theorem greedy139 [Fintype V] [Fintype C] {d : ℕ} (hr : ∀ x, (G.nb x).card = d)
    (hd : d < Fintype.card C) : Nonempty (G.State C) := by
  obtain ⟨s,hs⟩ := PartialZ50.dummy hr
  let e := (Fintype.equivFin C).symm
  obtain ⟨t⟩ := enlarge139 (G := G) (q := d+1) ⟨⟨s,hs⟩⟩ hd
  exact ⟨⟨e ∘ t.val,fun x y hy hxy => t.property x y hy (e.injective hxy)⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.enlarge139
#print axioms PaperB.Overlap107.greedy139
