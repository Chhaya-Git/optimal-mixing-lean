module
public import Shell120
public import Score120

@[expose] public section

/-! Normalize the directed empirical edge deviations by a common
radius. The extension by zero to forbidden pairs makes the matrix
symmetric while preserving its allowed row sums and quadratic form. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {N : C → Finset C} {d : ℕ} {M D R : ℝ}

def normal120 (N : C → Finset C) (x : C → C → ℝ) (R : ℝ) (i j : C) :=
  if j ∈ N i then x i j/R else 0

omit [Fintype C] in
theorem normal_row120 (N : C → Finset C) (x : C → C → ℝ) (R : ℝ) (i : C) :
    rowMass117 N (normal120 N x R) i = rowMass117 N x i / R := by
  rw [rowMass117,rowMass117,sum_div]
  exact sum_congr rfl fun _ h => ite_eq_left h

theorem normal_norm120 (N : C → Finset C) (x : C → C → ℝ) (R : ℝ) :
    normSq117 N (normal120 N x R) = normSq117 N x / R^2 := by
  rw [normSq117,normSq117,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun _ h => by rw [normal120,ite_eq_left h,div_pow]

theorem normal_inner120 (N : C → Finset C) (u x : C → C → ℝ) (R : ℝ) :
    inner117 N u (normal120 N x R) = inner117 N u x / R := by
  rw [inner117,inner117,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun _ h => by rw [normal120,ite_eq_left h,mul_div_assoc]

theorem normal_mem120 (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hcard : ∀ i, ((N i).card:ℝ) = D) (hM : 0 < M) (hm : M = (Fintype.card C:ℝ)*D)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hr : rev115 f) (hR : 0 < R)
    (hfar : ¬close117 N M (centre115 f) (words115 f) R)
    (hclose : close117 N M (centre115 f) (words115 f) (2*R)) :
    normal120 N (shift117 M (centre115 f) (words115 f)) R ∈ shell120 N := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    by_cases hj : j ∈ N i
    · rw [normal120,ite_eq_left hj,abs_div,abs_of_pos hR,div_le_iff₀ hR]
      exact (hclose i j hj).le
    rw [normal120,ite_eq_right hj,abs_zero]
    norm_num
  · intro i j
    by_cases hj : j ∈ N i
    · rw [normal120,ite_eq_left hj,normal120,ite_eq_left ((hs i j).mp hj),
        ports_shift120,ports_shift120,hr i j]
    rw [normal120,ite_eq_right hj,normal120,ite_eq_right (mt (hs i j).mpr hj)]
  · have ho := off117 hd (centre_law115 f) (words_law115 f)
      (fun a _ z hz => words_support115 f (E:=fun b w => ∀ i, w i ∈ N b) hv a z hz)
    have hy := (joint117 (centre_law115 f)
      (fun a h => freq_law (words_law115 f a h) hd)).1
    have hz : (∑ i, rowMass117 N (shift117 M (centre115 f) (words115 f)) i) = 0 :=
      zero_mass117 (y:=fun a b => centre115 f a * freq (words115 f a) b) hcard hM hm hy ho
    simp only [normal_row120,←sum_div,hz,zero_div]
  rw [normal_norm120,one_le_div (pow_pos hR 2)]
  exact energy_far117 hR.le hfar

end PaperB.Overlap107
#print axioms PaperB.Overlap107.normal_row120
#print axioms PaperB.Overlap107.normal_norm120
#print axioms PaperB.Overlap107.normal_inner120
#print axioms PaperB.Overlap107.normal_mem120
