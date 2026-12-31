module
public import Floor122
public import Negative122

@[expose] public section

/-! Every small arc has a lower estimate relative to the square root of the absolute Fourier integrand. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.near (H : Model120 N F D M μ) (hd : damped119 N μ) {ε : ℝ}
    (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (m n : ℕ) (a : reps118 N → Fin m),
      ‖(fun i => root119 m (a i)) - (1 : reps118 N → ℂ)‖ ≤ r/2 →
      let z := series118 N μ (fun i => root119 m (a i));
      -(ε * √(‖z‖^n)) ≤ (z^n).re := by
  obtain ⟨A,hA,h⟩ := H.taylor
  obtain ⟨c,s,hc,hs,ht⟩ := hd
  obtain ⟨t,hp,hb⟩ := negative122 hA hc he
  refine ⟨min s t,lt_min hs hp,?_⟩
  intro m n a ha
  let u := fun i => arc119 (a i)
  have hu : ‖u‖ ≤ min s t := arc_close119 a (lt_min hs hp) ha
  have hv := ht μ H.law (fun p => by linarith only [H.law.nn p]) u
    (hu.trans (min_le_left _ _))
  have hi := hb _ _ n (norm_nonneg u) (hu.trans (min_le_right _ _)) (h u).1 (h u).2 hv
  simp only [u,arc_root119] at hi
  exact hi

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.near
