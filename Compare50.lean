module
public import Incidence50

@[expose] public section

/-! Count both the ordinary empirical error and the move-weighted
empirical error after two independent levels of redraws. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Forecast50 Stable50 Incidence50 Moves49 Rates49
namespace Compare50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K u d : ℝ} {x : V} {i : ↥(L x)}

lemma τ_nn (V : Type*) [Fintype V] (ℓ : ℝ) : 0 ≤ τ V ℓ := by unfold τ; positivity

theorem ordinary (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (h : 0 ≤ d) (x : V) (ℓ : ℝ) :
    2 * τ V ℓ * (mass (Stationary45.many G L ℓ) - mass (wide G L ℓ x)) ≤
      4 * (τ V ℓ/512 + (1+d)^5) * Fintype.card (LState G L) := by
  have ht := τ_nn V ℓ
  have p := Forecast50.test (A G L x) (D G L x) (Y G L ℓ) (stable _ _ _ hd)
    (show 0 ≤ τ V ℓ/512+(1+d)^5 by positivity) (fun _ => 1) (Stationary45.many G L ℓ)
    (by positivity : 0 ≤ 2*τ V ℓ) (bad _ _)
  have h0 (X : Experiment (LState G L)) : condVar X (fun _ => 1) = 0 := by
    simp [condVar,Flags.tot,X.stochastic]
  simpa [part,mass,normSq,h0,wide] using p

theorem marked (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (h : 0 ≤ d) (hu : 1 ≤ u)
    (ℓ : ℝ) (F : Env G L x i → ℝ) :
    2 * τ V ℓ * (part F (Stationary45.many G (mark G L x i) ℓ) -
      part F (wide G (mark G L x i) ℓ x)) ≤
      4 * (τ V ℓ/512 + (1+d)^5) * normSq F + 12*u*(1+d)^2 * cost u F := by
  have ht := τ_nn V ℓ
  let M := mark G L x i
  have p := Forecast50.test (A G M x) (D G M x) (Y G M ℓ) (stable _ _ _ hd)
    (show 0 ≤ τ V ℓ/512+(1+d)^5 by positivity) F (Stationary45.many G M ℓ)
    (by positivity : 0 ≤ 2*τ V ℓ) (bad _ _)
  unfold wide
  unfold M at p
  linarith only [p, first hd hu F, second hd hu F]

def weighted (u ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (field (x:=x) (i:=i) u f) (wide G (mark G L x i) ℓ x)

theorem aggregate (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (h : 0 ≤ d) (hu : 1 ≤ u)
    (ℓ : ℝ) (f : LState G L → ℝ) :
    2 * τ V ℓ * (Graph49.empirical u ℓ f - weighted u ℓ f) ≤
      4 * (τ V ℓ/512 + (1+d)^5) * energy u f +
      12*u*(1+d)^2 * Derivative49.form u f (fun _ _ => 1) := by
  have p := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    marked hd h hu ℓ (field (x:=x) (i:=i) u f)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, total] at p
  simp only [Derivative49.form,one_mul]
  exact p

end Compare50
#print axioms Compare50.ordinary
#print axioms Compare50.aggregate
