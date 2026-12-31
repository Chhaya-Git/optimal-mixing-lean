module
public import FibreBB50

@[expose] public section

/-! Uniform regular graph consequence. The state space is nonempty on the spectral event. The fibre conclusion also uses a smaller ambient colouring. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace PathsBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open TargetBB50 RegimeF50 EnsembleY50
variable {J : ℕ} {K : ℝ}

omit [Fintype V] in
theorem of_colouring {I : Type*} [Fintype I]
    (h : 4*Fintype.card I ≤ 3*Fintype.card C) (s : G.State I) :
    Small G C := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card C by omega)
  let t : G.State C := ⟨fun x => e (s.val x),
    fun x y hy he => s.property x y hy (e.injective he)⟩
  exact ⟨univ.image e,t,by rw [card_image_of_injective _ e.injective,card_univ];exact h,
    fun x => mem_image.mpr ⟨s.val x,mem_univ _,rfl⟩⟩

def paths (G : Network V) (C : Type*) [Fintype C] (d m J : ℕ) (ℓ : ℝ) :=
  Centred45.residual G d → Nonempty (G.State C) ∧
    (Small G C → ∀ h : ℕ, h+4 ≤ threshold ℓ →
      ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ s t : G.State C, G.pin U s = G.pin U t → ReflTransGen (G.move U) s t)

theorem probability (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬paths G C d m J ℓ) ≤
      ProbabilityBA50.error (Fintype.card V) d ℓ := by
  refine (LawM50.mono d ?_).trans (ProbabilityBA50.conditions H.range hm)
  exact fun _ _ hf h => hf fun hs => ⟨ColourBA50.nonempty (h hs),
    fun small _ hh => FibreBB50.fibre H (h hs) small hh⟩

end PathsBB50
#print axioms PathsBB50.of_colouring
#print axioms PathsBB50.probability
