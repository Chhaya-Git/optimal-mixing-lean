module
public import Missing112
public import FactorSubset111

@[expose] public section

/-! A one-dimensional law can be lifted to a pair of independent
copies, while placing requirements only on the first coordinate.
This gives the single-axis drop and growth estimates directly. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {q d : ℕ} {p : Fin q → ℝ} {I : Finset (Fin q)} {K : ℝ}

def axis112 (p : Fin q → ℝ) (b : Cell q) := p b.1 * p b.2

theorem axis_row112 (hp : Law p) : lineRow (axis112 p) = p := by
  funext i
  simp only [lineRow,axis112,←mul_sum,hp.total,mul_one]

theorem axis_law112 (hp : Law p) : Law (axis112 p) := by
  refine ⟨fun b => mul_nonneg (hp.nn _) (hp.nn _),?_⟩
  rw [Fintype.sum_prod_type]
  change ∑ i, lineRow (axis112 p) i = 1
  rw [axis_row112 hp,hp.total]

theorem axis_chance112 (hp : Law p) (E : (Fin d → Fin q) → Prop) :
    chance (fun z : Fin d → Cell q => E (fun k => (z k).1)) (axis112 p) = chance E p := by
  unfold chance
  rw [←Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x
  · simp only [wordWeight,ite_eq_left hx,axis112,prod_mul_distrib,
      joinWords111,Equiv.coe_fn_mk,←mul_sum]
    rw [←Fintype.prod_sum (fun _ : Fin d => p),prod_eq_one (fun _ _ => hp.total),mul_one]
  have he (y : Fin d → Fin q) : ¬E (fun k => (joinWords111 d q (x,y) k).1) := hx
  simp only [wordWeight,ite_eq_right hx,ite_eq_right (he _),sum_const_zero]

theorem axis_cover112 (hp : Law p) (d : ℕ) (I : Finset (Fin q)) :
    covChance111 (axis112 p) d I ∅ = chance (d:=d) (needs111 I) p := by
  rw [←axis_chance112 hp]
  have h (w : Fin d → Fin q) : needs111 ∅ w := by simp [needs111]
  refine congrArg (fun E => chance (d:=d) E (axis112 p)) (funext fun z => propext ?_)
  simp only [cover111,h,and_true]

theorem axis_miss112 (hp : Law p) (d : ℕ) {i : Fin q} (hi : i ∈ I) :
    chance (d:=d) (needs111 (I.erase i)) p - chance (d:=d) (needs111 I) p =
      singletonLine111 d I p i := by
  rw [←axis_cover112 hp,←axis_cover112 hp,miss_row112 d hi,singletonLine111,
    ←axis_chance112 hp]
  have h (w : Fin d → Fin q) : lack111 ∅ w = ∅ := by simp [lack111]
  refine congrArg (fun E => chance (d:=d) E (axis112 p)) (funext fun z => propext ?_)
  simp only [pattern111,h,and_true]

theorem axis_drop112 (hp : Law p) (hd : Drop112 d (axis112 p) I ∅ K)
    {A : Finset (Fin q)} (hA : A ⊆ I) (i : Fin q) :
    chance (d:=d) (needs111 (A.erase i)) p ≤ K * chance (d:=d) (needs111 A) p := by
  rw [←axis_cover112 hp,←axis_cover112 hp]
  exact (hd A ∅ hA Subset.rfl).1 i

theorem axis_steps112 (hp : Law p) (I : Finset (Fin q)) :
    Monotone (fun n => chance (d:=n) (needs111 I) p) := by
  intro m n h
  dsimp only
  rw [←axis_cover112 hp,←axis_cover112 hp]
  exact cov_steps111 (axis_law112 hp) I ∅ h

theorem axis_nn112 (hp : Law p) (d : ℕ) (I : Finset (Fin q)) :
    0 ≤ chance (d:=d) (needs111 I) p := by
  rw [←axis_cover112 hp]
  exact cov_nn111 (axis_law112 hp) d I ∅

end PaperB.Overlap107
#print axioms PaperB.Overlap107.axis_chance112
#print axioms PaperB.Overlap107.axis_cover112
#print axioms PaperB.Overlap107.axis_miss112
#print axioms PaperB.Overlap107.axis_drop112
#print axioms PaperB.Overlap107.axis_steps112
#print axioms PaperB.Overlap107.axis_nn112
