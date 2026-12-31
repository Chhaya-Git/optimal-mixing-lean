module
public import RootBound116
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! The transition on ordered pairs of distinct colours. The diagonal
is ignored throughout. The sum of the incoming entries after one step
equals the previous sum of outgoing entries at the same colour. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1300000
variable {q : ℕ}

def step116 (θ : ℝ) (f : Fin q → Fin q → ℂ) (i j : Fin q) : ℂ :=
  if i = j then 0 else ((((1-θ)/((q:ℝ)-1)):ℝ):ℂ) *
    (∑ k ∈ univ.erase j, f j k) + (θ:ℂ) * f j i

def row116 (f : Fin q → Fin q → ℂ) (i : Fin q) := ∑ j ∈ univ.erase i, f i j
def col116 (f : Fin q → Fin q → ℂ) (j : Fin q) := ∑ i ∈ univ.erase j, f i j

theorem row_col116 (f : Fin q → Fin q → ℂ) :
    (∑ i, row116 f i) = ∑ j, col116 f j := by
  have he (i : Fin q) : univ.erase i = univ.filter fun j => j ≠ i := by ext; simp
  simp only [row116,col116,he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [ne_comm]

theorem step_col116 (hq : 2 ≤ q) (θ : ℝ) (f : Fin q → Fin q → ℂ) (j : Fin q) :
    col116 (step116 θ f) j = row116 f j := by
  have h (i : Fin q) (hi : i ∈ univ.erase j) :
      step116 θ f i j =
        ((((1-θ)/((q:ℝ)-1)):ℝ):ℂ) * row116 f j + (θ:ℂ) * f j i := by
    rw [step116,ite_eq_right (mem_erase.mp hi).1]
    rfl
  have he : ((q:ℝ)-1) ≠ 0 := by
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hh : ((((q:ℝ)-1):ℝ):ℂ) * ((((1-θ)/((q:ℝ)-1)):ℝ):ℂ) = 1-(θ:ℂ) := by
    rw [←Complex.ofReal_mul,mul_div_cancel₀ _ he]
    push_cast
    rfl
  rw [col116,sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    ←mul_sum,←mul_assoc,←Complex.ofReal_natCast,Nat.cast_sub (by omega),Nat.cast_one,hh]
  change (1-(θ:ℂ))*row116 f j + (θ:ℂ)*row116 f j = _
  ring

theorem step_total116 (hq : 2 ≤ q) (θ : ℝ) (f : Fin q → Fin q → ℂ) :
    (∑ i, row116 (step116 θ f) i) = ∑ i, row116 f i := by
  rw [row_col116]
  exact sum_congr rfl fun j _ => step_col116 hq θ f j

theorem step_row116 (θ : ℝ) (f : Fin q → Fin q → ℂ)
    (hz : (∑ i, row116 f i) = 0) (i : Fin q) :
    row116 (step116 θ f) i =
      -((((1-θ)/((q:ℝ)-1)):ℝ):ℂ)*row116 f i + (θ:ℂ)*col116 f i := by
  have h (j : Fin q) (hj : j ∈ univ.erase i) :
      step116 θ f i j =
        ((((1-θ)/((q:ℝ)-1)):ℝ):ℂ) * row116 f j + (θ:ℂ) * f j i := by
    rw [step116,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
    rfl
  rw [row116,sum_congr rfl h,sum_add_distrib,←mul_sum,←mul_sum,
    sum_erase_eq_sub (mem_univ i),hz,zero_sub,mul_neg,neg_mul]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_col116
#print axioms PaperB.Overlap107.step_col116
#print axioms PaperB.Overlap107.step_total116
#print axioms PaperB.Overlap107.step_row116
