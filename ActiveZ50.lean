module
public import AuxZ50

@[expose] public section

/-! The two-round property for all proper partial colourings with a sufficiently large active palette. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace ActiveZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50 PartialZ50
variable {S : Finset V}

def poor (G : Network V) (S : Finset V) (σ : V → C) (B : Finset C) (ℓ : ℝ) :=
  univ.filter fun v => (legal G S σ B v).card ≤ threshold ℓ

def maxPoor (n a : ℕ) (ℓ : ℝ) : ℝ :=
  if (a:ℝ) ≤ 99/100*n then tiny ℓ else 99/100

def Active (G : Network V) (C : Type*) [Fintype C] (ℓ : ℝ) :=
  ∀ (S : Finset V) (σ : V → C) (B : Finset C),
    proper G S σ → (∀ x ∈ S, σ x ∈ B) →
    shrink (Fintype.card V) (Fintype.card C) S.card B.card →
    ((poor G S σ B ℓ).card:ℝ) ≤ maxPoor (Fintype.card V) S.card ℓ * Fintype.card V

abbrev Aug (C : Type*) (d : ℕ) := C ⊕ Fin (d+1)

def early (B : Finset C) (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  99/100*(Fintype.card C:ℝ) ≤ B.card ∧
    ∃ σ : V → Aug C d, event (AuxZ50.tagged (Fin (d+1)) B) σ d (threshold ℓ)
      (99/100) (99/100) (ceiling B.card (Fintype.card C) ℓ 1) ℓ G

def late (B : Finset C) (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  (Fintype.card C:ℝ)/5 ≤ B.card ∧
    ∃ σ : V → Aug C d, event (AuxZ50.tagged (Fin (d+1)) B) σ d (threshold ℓ)
      0 (tiny ℓ) (ceiling B.card (Fintype.card C) ℓ (999/1000)) ℓ G

omit [Fintype C] in
lemma mass (G : Network V) (S : Finset V) (σ : V → C) (B : Finset C)
    (τ : V → Fin (d+1)) (ℓ : ℝ) :
    Rare44.mass (fun v => (choices G (AuxZ50.tagged (Fin (d+1)) B)
      (AuxZ50.fill S σ τ) v).card ≤ threshold ℓ) = ((poor G S σ B ℓ).card:ℝ) := by
  simp only [AuxZ50.choices,AuxZ50.card]
  rw [mass_eq_card,poor]
  congr 3

theorem witness (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hd : ∀ v, (G.nb v).card = d) (hs : Centred45.residual G d)
    (hf : ¬Active G C ℓ) :
    ∃ B : Finset C, early B d ℓ G ∨ late B d ℓ G := by
  unfold Active at hf
  push Not at hf
  obtain ⟨S,σ,B,hσ,hB,hu,hp⟩ := hf
  obtain ⟨τ,hτ⟩ := dummy hd
  have ht := AuxZ50.proper hσ hτ
  rw [← mass _ _ _ _ τ,maxPoor] at hp
  unfold shrink at hu
  refine ⟨B,?_⟩
  split at hp
  · rename_i ha
    refine Or.inr ⟨colors H (Nat.cast_nonneg _) hu,_,ht,hs,?_,?_,hp⟩
    · rw [zero_mul]; positivity
    rw [AuxZ50.active hB]
    exact WindowZ50.far H ha hu
  rename_i ha
  have he : (S.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  refine Or.inl ⟨near H (le_of_not_ge ha) hu,_,ht,hs,?_,?_,hp⟩
  · rw [AuxZ50.active hB]
    exact le_of_not_ge ha
  rw [AuxZ50.active hB]
  exact WindowZ50.full H he hu

end ActiveZ50
#print axioms ActiveZ50.witness
