module
public import Local50

@[expose] public section

/-! The weighted square argument up to its rate error. Weights can be
asymmetric. All contributions involving the change of a rate occur
on adjacent pairs, where the entries of the weights are one. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Forms50 Moment50 Cells50 Local50
open Rates49 (rate)
namespace Square50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t r q : LState G L} {w : V → V → ℝ}

structure Weights (G : Network V) (w : V → V → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ w x y
  diag : ∀ x, w x x = 1
  edge : ∀ x, ∀ y ∈ G.nb x, w x y = 1

def off (w M : V → V → ℝ) := ∑ x, ∑ y ∈ univ.erase x, w x y * M x y

def error (u : ℝ) (f : LState G L → ℝ) := ∑ x, ∑ y ∈ G.nb x, defect u f x y

lemma restrict (hw : Weights G w) (M : V → V → ℝ)
    (h : ∀ x y, y ∉ G.nb x → M x y = 0) : off w M = ∑ x, ∑ y ∈ G.nb x, M x y := by
  refine sum_congr rfl fun x _ => ?_
  have sub : G.nb x ⊆ univ.erase x :=
    fun y hy => mem_erase.mpr ⟨fun e => G.loopless x (by subst y; exact hy), mem_univ _⟩
  rw [← sum_subset sub (show ∀ y ∈ univ.erase x, y ∉ G.nb x → w x y * M x y = 0 from
    fun y _ hy => by rw [h _ _ hy,mul_zero])]
  exact sum_congr rfl fun y hy => by rw [hw.edge x y hy,one_mul]

lemma transpose (M : V → V → ℝ) : (∑ x, ∑ y ∈ G.nb x, M x y) =
    ∑ x, ∑ y ∈ G.nb x, M y x := by
  have e (x : V) (f : V → ℝ) : (∑ y ∈ G.nb x, f y) =
      ∑ y, if y ∈ G.nb x then f y else 0 := (Fintype.sum_ite_mem _ _).symm
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.sym x y]

lemma edges (u : ℝ) (f : LState G L → ℝ) (hw : Weights G w) :
    off w (clash u f) = conflict u f := by
  rw [restrict hw _ (fun _ _ => clash_zero u f)]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y hy => by
    simp only [clash,incompatible,hy,true_and]

lemma expand (u : ℝ) (f : LState G L → ℝ) (hw : Weights G w) :
    weighted u f w = Graph49.diagonal u f / 2 + conflict u f + off w (agree u f) := by
  rw [diagonal_eq, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), pair_sum, ← edges u f hw]
  simp only [off,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_sum_erase _ _ (mem_univ x), hw.diag, one_mul,add_assoc, ← sum_add_distrib]
  simp only [sq]
  refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
  rw [product u f (mem_erase.mp hy).1.symm,mul_add]

lemma off_pair (u : ℝ) (f : LState G L → ℝ) (hw : Weights G w) :
    Derivative49.form u f w / 8 ≤ 4 * off w (agree u f) +
      5/2 * error u f + 2 * error u f := by
  have h1 : off w (defect u f) = error u f := restrict hw _ (fun _ _ => defect_zero u f)
  have h2 : off w (fun x y => defect u f y x) = error u f :=
    (restrict hw _ (fun x y he => defect_zero u f (fun h => he ((G.sym x y).mpr h)))).trans
      (transpose (G:=G) (defect u f)).symm
  calc
    _ ≤ 4 * off w (agree u f) + 5/2 * off w (defect u f) +
        2 * off w (fun x y => defect u f y x) := by
      rw [form]
      simp only [off,sum_div,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (Local50.pair u f x y) (hw.nn x y)]
    _ = _ := by rw [h1,h2]

theorem square (u : ℝ) (f : LState G L → ℝ) (hw : Weights G w) :
    Graph49.diagonal u f / 2 + conflict u f + Derivative49.form u f w / 32 ≤
      weighted u f w + 9/8 * error u f := by
  rw [expand u f hw]
  linarith only [off_pair u f hw]

lemma absorb (u : ℝ) (f : LState G L → ℝ) (hw : Weights G w)
    (he : error u f ≤ Graph49.diagonal u f / 5 + Derivative49.form u f w / 72) :
    squareBound u (1/64) f w := by
  unfold squareBound
  linarith only [he, square u f hw, Moment50.diag_nn u f]

end Square50
#print axioms Square50.expand
#print axioms Square50.square
#print axioms Square50.absorb
