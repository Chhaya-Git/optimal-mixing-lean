module
public import Stable50

@[expose] public section

/-! The two redraws omit the mark. Each active site contributes to
the variance estimate at no more than (1+d)² roots. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Locality45 Forecast50 Stable50 Moves49
namespace Incidence50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {u d : ℝ} {x : V} {i : ↥(L x)}

lemma count (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (S : V → Finset V)
    (he : ∀ v, ∀ y ∈ S v, reach G 2 v y ∧ y ≠ x)
    (c : V → ℝ) (hc : ∀ y, 0 ≤ c y) :
    ∑ v, ∑ y ∈ S v, c y ≤ (1+d)^2 * ∑ y ∈ univ.erase x, c y := by
  calc
    _ ≤ ∑ v, ∑ y ∈ univ.erase x, if reach G 2 y v then c y else 0 := by
      refine sum_le_sum fun v _ => ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hc y)
      intro y hy
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(he v y hy).2,mem_univ _⟩,
        Bridge48.reverse (he v y hy).1⟩
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Volume45.ball_card d hd y 2) (hc y)

def cost (u : ℝ) (F : Env G L x i → ℝ) :=
  ∑ y ∈ univ.erase x, Derivative49.site u F y

lemma nonneg (u : ℝ) (F : Env G L x i → ℝ) : 0 ≤ cost u F :=
  sum_nonneg fun y _ => Star50.site_nn u F y

lemma sum_cost (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (hu : 1 ≤ u) (S : V → Finset V)
    (hi : ∀ v, Indep G (S v)) (he : ∀ v, ∀ y ∈ S v, reach G 2 v y ∧ y ≠ x)
    (F : Env G L x i → ℝ) :
    ∑ v, condVar (experiment (mark G L x i) (S v) 0) F ≤
      2*u*((1+d)^2 * cost u F) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (count hd S he _ (Star50.site_nn u F)) (by linarith : 0 ≤ 2*u))
  rw [mul_sum]
  refine sum_le_sum fun v _ => (Product48.both _ 0 F (S v) (hi v)).2.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => Star50.variance hu F y

lemma first (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (hu : 1 ≤ u)
    (F : Env G L x i → ℝ) :
    ∑ v, condVar (Fibre44.redraw (A G (mark G L x i) x v)) F ≤
      2*u*((1+d)^2 * cost u F) := by
  refine sum_cost hd hu (fun v => Shape45.I G v v x)
    (fun v => Shape45.I_indep G v v x) ?_ F
  intro v y hy
  exact ⟨mono (by decide : 1 ≤ 2) (child hy),
    Shape45.avoid_x G hy (Shape45.dir_child G (Shape45.I_mem G hy))⟩

lemma second (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (hu : 1 ≤ u)
    (F : Env G L x i → ℝ) :
    ∑ v, condVar (Fibre44.redraw (D G (mark G L x i) x v)) F ≤
      2*u*((1+d)^2 * cost u F) := by
  refine sum_cost hd hu (fun v => Shape45.U G v v x)
    (fun v => Shape45.U_indep G v v x) ?_ F
  intro v y hy
  exact ⟨sites hy,(Shape45.U_avoids G hy).2.2⟩

end Incidence50
#print axioms Incidence50.first
#print axioms Incidence50.second
