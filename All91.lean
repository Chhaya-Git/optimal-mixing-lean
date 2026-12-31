module
public import Spectral91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real Finset EnsembleY50
variable {V : Type*} [Fintype V] [Nonempty V]
    {d M Q : ℕ} {ℓ C₀ B : ℝ}

/-- Every palette between 2 and q is tested. The hypothesis on the
deficit in countProperty limits the permitted exterior sizes. -/
def allPalettes (d Q : ℕ) (ℓ C₀ B : ℝ) (G : Network V) : Prop :=
  ∀ m ∈ Icc 1 Q, countProperty d Q m ℓ C₀ B (none : Option (Fin (m+1))) G

theorem BandData.all_palettes (a : BandData V d M Q ℓ C₀ B) :
    uniform d (fun G : Network V => ¬allPalettes d Q ℓ C₀ B G) ≤
      8*(d:ℝ)^3/Fintype.card V + Q * exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) := by
  let bad (m : ℕ) (G : Network V) := Centred45.residual G d ∧
    ¬countProperty d Q m ℓ C₀ B (none : Option (Fin (m+1))) G
  have hw (G : Network V) (hg : ¬allPalettes d Q ℓ C₀ B G) :
      ¬Centred45.residual G d ∨ ∃ m ∈ Icc 1 Q, bad m G := by
    by_cases hs : Centred45.residual G d
    · unfold allPalettes at hg
      push Not at hg
      obtain ⟨m,hm,h⟩ := hg
      exact Or.inr ⟨m,hm,hs,h⟩
    · exact Or.inl hs
  refine (UnionH50.two d hw).trans (add_le_add a.spectrum ?_)
  refine (UnionH50.union d (Icc 1 Q) bad (fun _ h => h)).trans ?_
  have hc : (Icc 1 Q).card = Q := by rw [Nat.card_Icc]; omega
  have hu : ∀ m ∈ Icc 1 Q, uniform d (bad m) ≤ exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) := by
    intro m hm
    exact a.single_palette (none : Option (Fin (m+1))) (by simp)
      (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  simpa only [sum_const,nsmul_eq_mul,hc] using sum_le_sum hu

end PaperB.Penalty87
#print axioms PaperB.Penalty87.BandData.all_palettes
