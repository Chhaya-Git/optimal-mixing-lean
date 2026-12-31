module
public import Radius50

@[expose] public section

/-! The predicted number of short lists changes by at most the size
of a radius-five ball after redrawing the two levels at any root. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Locality45 Forecast50
namespace Stable50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]

def A (G : Network V) (L : V → Finset C) (x v : V) :=
  lab (G:=G) L (Shape45.I G v v x) 0

def D (G : Network V) (L : V → Finset C) (x v : V) :=
  lab (G:=G) L (Shape45.U G v v x) 0

def Y (G : Network V) (L : V → Finset C) (ℓ : ℝ) (v : V) (s : LState G L) :=
  Frame45.short L ℓ s v

def τ (V : Type*) [Fintype V] (ℓ : ℝ) := (Fintype.card V : ℝ) / ℓ^10

def wide (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) :=
  high (A G L x) (D G L x) (Y G L ℓ) (τ V ℓ / 512)

variable {G : Network V} {L : V → Finset C} {ℓ d : ℝ} {s r t : LState G L} {x v y : V}

omit [Fintype V] in
lemma child (hy : y ∈ Shape45.I G v v x) : reach G 1 v y :=
  step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp (Shape45.I_mem G hy))

lemma far (hp : 0 < (Fibre44.redraw (D G L x v)).P s r)
    (hq : 0 < (Fibre44.redraw (A G L x v)).P r t)
    (hy : ¬reach G 5 v y) : Radius50.same y 3 s t := by
  intro z hz
  have h : ¬reach G 2 v z := fun he => hy (Bridge48.join he (Bridge48.reverse hz))
  have h1 := (Root44.support L 0 (Shape45.U_indep G v v x) hp).1 z (fun e => h (sites e))
  have h2 := (Root44.support L 0 (Shape45.I_indep G v v x) hq).1 z
    (fun e => h (mono (by decide : 1 ≤ 2) (child e)))
  exact h1.symm.trans h2.symm

theorem stable (L : V → Finset C) (ℓ : ℝ) (x : V)
    (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) :
    Stable (A G L x) (D G L x) (Y G L ℓ) ((1+d)^5) := by
  intro v s r t hp hq
  refine le_trans ?_ (add_le_add le_rfl ((mass_eq_card (reach G 5 v)).trans_le
    (Volume45.ball_card d hd v 5)))
  rw [prediction,prediction,mass, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : reach G 5 v y
  · have hb : Copy50.unitTest (pair (A G L x y) (D G L x y) (Y G L ℓ y)) :=
      Copy50.unit _ (Copy50.unit _ (Copy50.indicator _))
    rw [ind_pos hy]
    exact (hb s).2.trans (le_add_of_nonneg_left (hb t).1)
  rw [ind_neg hy,add_zero]
  exact le_of_eq (Radius50.two ℓ y x s t (far hp hq hy))

omit [Fintype C] in
lemma bad (L : V → Finset C) (ℓ : ℝ) (s : LState G L) (hs : Stationary45.many G L ℓ s) :
    2 * τ V ℓ ≤ ∑ v, ind (Y G L ℓ v s) := by
  change _ ≤ mass (Frame45.short L ℓ s)
  rw [mass_eq_card,τ,← mul_div_assoc]
  exact le_of_lt hs

end Stable50
#print axioms Stable50.stable
