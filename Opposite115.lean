module
public import Histogram115

@[expose] public section

/-! Each pair of ports contributes once to each orientation. The label of
the first port determines the second, so an admissible labelling has an
injective projection to one label per pair. Its empirical product weight
on that projection is the square root of the full product weight. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

variable {I J A : Type}

def opp115 (e : J × Bool ≃ I) (R : A → A) (g : I → A) :=
  ∀ j, g (e (j,true)) = R (g (e (j,false)))

namespace opp115
variable {e : J × Bool ≃ I} {R : A → A} {g : I → A}

theorem ext {g' : I → A} (h : opp115 e R g) (h' : opp115 e R g')
    (he : ∀ j, g (e (j,false)) = g' (e (j,false))) : g = g' := by
  funext i
  obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective i
  cases u
  · exact he j
  rw [h j,h' j,he j]

variable [Fintype I] [Fintype J]

theorem symm (h : opp115 e R g) (hr : Function.Involutive R) (a : A) :
    emp115 g (R a) = emp115 g a := by
  unfold emp115 hist115
  rw [←sum_boole,←sum_boole,←Equiv.sum_comp e,←Equiv.sum_comp e,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he (b : A) : b = R a ↔ R b = a :=
    ⟨fun hb => (congrArg R hb).trans (hr a),fun hb => (hr b).symm.trans (congrArg R hb)⟩
  rw [Fintype.sum_bool,Fintype.sum_bool,h j,hr.injective.eq_iff,he,add_comm]

theorem weight_sq (h : opp115 e R g) (hr : Function.Involutive R) :
    (∏ j, emp115 g (g (e (j,false))))^2 = ∏ i, emp115 g (g i) := by
  rw [sq,←prod_mul_distrib]
  conv_rhs => rw [←Equiv.prod_comp e,Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool,h j,h.symm hr]

variable [Fintype A] [Nonempty I]

theorem weight (h : opp115 e R g) (hr : Function.Involutive R) :
    (∏ j, emp115 g (g (e (j,false)))) =
      exp (-((Fintype.card I:ℝ)/2) * entropy (emp115 g)) := by
  have hp : 0 ≤ ∏ j, emp115 g (g (e (j,false))) :=
    prod_nonneg fun _ _ => (empirical_law115 g).nn _
  apply (sq_eq_sq₀ hp (exp_pos _).le).mp
  rw [h.weight_sq hr,empirical_weight115,sq,←exp_add]
  congr 1
  ring

end opp115

variable [Fintype I] [Fintype J] [Nonempty I] [Fintype A]

theorem opposite_bound115 (e : J × Bool ≃ I) {R : A → A} (hr : Function.Involutive R)
    (f : I → A) :
    ((univ.filter fun g : I → A => table115 g = table115 f ∧ opp115 e R g).card:ℝ) ≤
      exp ((Fintype.card I:ℝ)/2 * entropy (emp115 f)) := by
  let S := univ.filter fun g : I → A => table115 g = table115 f ∧ opp115 e R g
  let first : (I → A) → J → A := fun g j => g (e (j,false))
  have hinj : Set.InjOn first ↑S := by
    intro g hg g' hg' he
    exact ((mem_filter.mp hg).2.2).ext (mem_filter.mp hg').2.2 (congrFun he)
  have hw (g : I → A) (hg : g ∈ S) :
      (∏ j, emp115 f (first g j)) = exp (-((Fintype.card I:ℝ)/2) * entropy (emp115 f)) := by
    obtain ⟨ht,ho⟩ := (mem_filter.mp hg).2
    rw [←same_table115 ht]
    exact ho.weight hr
  have hp := empirical_law115 f
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun l : J → A => ∏ j, emp115 f (l j))
    (subset_univ (S.image first)) (fun _ _ _ => prod_nonneg fun _ _ => hp.nn _)
  rw [sum_image hinj,sum_congr rfl hw,sum_const,nsmul_eq_mul,
    ←Fintype.prod_sum (fun _ : J => emp115 f)] at h
  simp only [hp.total,prod_const_one,neg_mul,exp_neg,←div_eq_mul_inv] at h
  simpa using (div_le_iff₀ (exp_pos _)).mp h

/-- Independent label draws, before conditioning on the table. -/
theorem opposite_mass115 (e : J × Bool ≃ I) {R : A → A} (hr : Function.Involutive R)
    (f : I → A) :
    (∑ g ∈ univ.filter (fun g : I → A => table115 g = table115 f ∧ opp115 e R g),
      ∏ i, emp115 f (g i)) ≤ exp (-((Fintype.card I:ℝ)/2) * entropy (emp115 f)) := by
  have hw (g : I → A)
      (hg : g ∈ univ.filter (fun g : I → A => table115 g = table115 f ∧ opp115 e R g)) :
      (∏ i, emp115 f (g i)) = exp (-(Fintype.card I:ℝ) * entropy (emp115 f)) := by
    rw [←same_table115 (mem_filter.mp hg).2.1]
    exact empirical_weight115 g
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (opposite_bound115 e hr f) (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.opp115.ext
#print axioms PaperB.Overlap107.opp115.symm
#print axioms PaperB.Overlap107.opp115.weight
#print axioms PaperB.Overlap107.opposite_bound115
#print axioms PaperB.Overlap107.opposite_mass115
