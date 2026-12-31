module
public import JSTail
public import JSGroupTail
public import Histogram89

@[expose] public section

/-! Exact marginal distribution of independent marks on any specified
set of stubs, and pairing two independent label families. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCond
open Real Finset JSTail
set_option maxHeartbeats 1500000

variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem first_block {p : A → ℝ} (hp : Law p) (F : (Y → A) → ℝ) :
    (∑ g : Y ⊕ Z → A, iid118 p g * F (fun y => g (.inl y))) =
      ∑ h : Y → A, iid118 p h * F h := by
  let e := (Equiv.sumArrowEquivProdArrow Y Z A).symm
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have h (z : Z → A) : iid118 p (e (y,z)) = iid118 p y * iid118 p z := by
    rw [iid118,Fintype.prod_sum_type]
    rfl
  simp_rw [h]
  change (∑ z : Z → A, (iid118 p y * iid118 p z) * F y) = _
  rw [←sum_mul,←mul_sum,(iid_law (V:=Z) hp).total,mul_one]

theorem restrict_marks {p : A → ℝ} (hp : Law p) (e : Y ↪ X) (F : (Y → A) → ℝ) :
    (∑ g : X → A, iid118 p g * F (fun y => g (e y))) =
      ∑ h : Y → A, iid118 p h * F h := by
  let Z := {x : X // x ∉ Set.range e}
  let u : Y ⊕ Z ≃ X := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl Z)).trans (Equiv.sumCompl (· ∈ Set.range e))
  let v := Equiv.arrowCongr u (Equiv.refl A)
  rw [←Equiv.sum_comp v,←first_block (Z:=Z) hp F]
  refine sum_congr (by ext; simp) fun g _ => ?_
  have he (y : Y) : v g (e y) = g (.inl y) := by
    change g (u.symm (u (.inl y))) = _
    rw [Equiv.symm_apply_apply]
  have hw : iid118 p (v g) = iid118 p g := by
    rw [iid118,iid118]
    exact Equiv.prod_comp u.symm (fun i => p (g i))
  rw [hw]
  exact congrArg (fun t => iid118 p g * F t) (funext he)

theorem independent_pair (p : A → ℝ) (b : B → ℝ) (F : (Y → A × B) → ℝ) :
    (∑ y : Y → A, iid118 p y * ∑ g : Y → B, iid118 b g *
      F (fun t => (y t,g t))) =
      ∑ w : Y → A × B, iid118 (fun x : A × B => p x.1 * b x.2) w * F w := by
  let e := (Equiv.arrowProdEquivProdArrow Y (fun _ => A) (fun _ => B)).symm
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [←mul_assoc,iid118,iid118,←prod_mul_distrib]
  rfl

theorem curry_pair (p : A → ℝ) (F : (Y → Z → A) → ℝ) :
    (∑ w : Y × Z → A, iid118 p w * F (fun y z => w (y,z))) =
      ∑ v : Y → Z → A, iid118 (iid118 p) v * F v := by
  rw [←Equiv.sum_comp (Equiv.curry Y Z A).symm]
  refine sum_congr rfl fun w _ => ?_
  rw [iid118,Fintype.prod_prod_type]
  rfl

end PaperB.Overlap107.JSCond
#print axioms PaperB.Overlap107.JSCond.first_block
#print axioms PaperB.Overlap107.JSCond.restrict_marks
#print axioms PaperB.Overlap107.JSCond.independent_pair
#print axioms PaperB.Overlap107.JSCond.curry_pair
