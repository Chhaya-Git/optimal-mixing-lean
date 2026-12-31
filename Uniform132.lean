module
public import Identity132
public import Cell132
public import Remainder132

@[expose] public section

/-! Uniform approximation of the logarithmic weight on the entire central window. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

theorem Model120.uniform132 (H : Model120 N F D M μ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
      (_e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      ∀ f : V → marked118 C d, (∀ v i, (f v).2 i ∈ N (f v).1) →
      returns118 N f →
      close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V)) →
      |log (M ^ Fintype.card J * weight118 J N f) - gaussianLog132 N M f| < η := by
  let a := (d:ℝ)/M
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr H.dp) H.mp
  have h := sum_error132 (B := reps118 N) H.dp (raw132 a) (quad132 a)
    (fun n j => |offset132 (a*n) j| ≤ M*window117 n)
    (fun _ hδ => cell132 ha H.mp hδ) η hη
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp h
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV f hv hr hc
  have hrev := (rev_iff118 H.dp H.symm H.loop f hv).mpr hr
  rw [H.identity132 e f hv hrev]
  have he : Fintype.card V * d = 2*Fintype.card J := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using half_card120 e
  exact h₀ _ hV _ (fun b => hist115 (ports115 f) b.val) he (shift132 H.dp H.mp f hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.uniform132
