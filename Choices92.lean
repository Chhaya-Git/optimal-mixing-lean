module
public import Profile92

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset Penalty87
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

/-- An event uniform over all proposed partial colourings c, flexible sets F
and sets Y, Z of centres. The assumptions allow centres outside the coloured
set, and c need not be a proper colouring. -/
def manyChoices (d : ℕ) (r ℓ K f : ℝ) (blank : α) (G : Network V) : Prop :=
  ∀ (c : V → α) (F : Finset V), eligible d r f c blank F →
    ∀ Y : Finset V, (Fintype.card V:ℝ)/10000 ≤ Y.card →
    (∀ x ∈ Y, (missing G c blank x:ℝ) ≤ ℓ) →
    ∀ Z : Finset V, (∀ x ∈ Z, (released G c F (required c blank) x:ℝ) ≤ threshold K f ℓ) →
    (Z.card:ℝ) < (Fintype.card V:ℝ)/10000

theorem choices {d : ℕ} {r ℓ K f : ℝ} (hd : 16 ≤ d)
    (hn : (d:ℝ)^3 ≤ Fintype.card V) (hm : Even (Fintype.card V*d))
    (hl : log (d:ℝ) = ℓ) (hc : (Fintype.card α:ℝ)*4 ≤ exp (2*ℓ))
    (h : Scale d r ℓ K f) (blank : α) :
    EnsembleY50.uniform d (fun G : Network V => ¬ manyChoices d r ℓ K f blank G) ≤
      exp (-(Fintype.card V:ℝ)*ℓ) := by
  have hdn : d < Fintype.card V := by
    have hn' : d^3 ≤ Fintype.card V := by exact_mod_cast hn
    have h₂ : 2 ≤ d*d := by nlinarith
    have h₃ : 2*d ≤ d^3 := by rw [pow_succ,sq]; exact Nat.mul_le_mul_right d h₂
    omega
  refine union_all hd hdn hm hl hc _ (witness d r ℓ K f blank) ?_
    (witness_tail (by omega) hn h blank)
  intro G hG
  unfold manyChoices at hG
  push Not at hG
  obtain ⟨c,F,he,Y,hy,hmiss,Z,hrel,hz⟩ := hG
  by_cases hw : firstTest d ℓ c blank
  · exact ⟨c,F,Y,he,hy,by simpa only [hw, ↓reduceIte] using hmiss⟩
  · exact ⟨c,F,Z,he,hz,by simpa only [hw, ↓reduceIte] using hrel⟩

end PaperB.Tables92
#print axioms PaperB.Tables92.choices
