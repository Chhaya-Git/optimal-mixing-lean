module
public import Bridge64

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}

theorem probability64 (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V => ¬G.ready64 C d m J ℓ K) ≤
      fraction_error (Fintype.card V) d ℓ := by
  have hd := H.range.data
  obtain ⟨N,g,_,hu⟩ := off_band_exposure H.off_data H.degree hm
  have h₃ := UnionH50.two
    (Q:=fun G : Network V => PairsP50.failure G ℓ ∨
      ¬CoverH50.all G (Fintype.card C) ℓ R (ChooseH50.slack ℓ K R) (T K))
    d (fun _ h => h)
  have h₄ := h₃.trans (add_le_add (PairsP50.probability hd) (CoverH50.probability (band64 H).1))
  have hg : EnsembleY50.uniform d (fun G : Network V => ¬G.basic64 C m J ℓ K) ≤
      1/(d:ℝ)^Fintype.card V + 4*exp (-ScopeH50.size (Fintype.card V) d ℓ) := by
    refine le_trans (UnionH50.two d ?_) ((add_le_add hu h₄).trans (le_of_eq (by ring)))
    intro G hG
    by_contra! h
    exact hG ⟨h.2.1,h.2.2,_,N,g,h.1⟩
  have ht := LawM50.combine (Q:=fun G : Network V => unicyclic G ∧ few G) d
    (GeometryG50.single hd) (GeometryG50.empirical hd) (fun _ _ => And.intro)
  exact LawM50.combine d
    (LawM50.combine d
      (LawM50.combine d hg (ChoicesM50.probability hd) (fun _ _ => And.intro))
      ht (fun _ _ => And.intro))
    (FractionF50.probability H.range hm) (fun _ _ => And.intro)

#print axioms probability64

end PaperB.Network
