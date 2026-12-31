module
public import Colours38

@[expose] public section

/-! §18. Four-corner products and deterministic budgets. The bound by
the common comparison matrix on each corner is an input. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperB.Weights

/-- With horizontal differences h,k and vertical differences p,r,
each product uses exactly one of the four corners. -/
lemma four {Q A B C D h k p r : ℝ} (hq : 0 ≤ Q)
    (ha : Q ≤ A) (hb : Q ≤ B) (hc : Q ≤ C) (hd : Q ≤ D) (he : h-k = p-r) :
    Q * |h^2-k^2| ≤ A * (|h| * |p|) + B * (|h| * |r|) +
                   C * (|k| * |p|) + D * (|k| * |r|) := by
  calc
    _ = Q * (|h+k| * |p-r|) := by rw [sq_sub_sq, he, abs_mul]
    _ ≤ Q * ((|h|+|k|) * (|p|+|r|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (abs_add_le _ _) (abs_sub _ _)
        (abs_nonneg _) (by positivity)) hq
    _ = Q * (|h| * |p|) + Q * (|h| * |r|) + Q * (|k| * |p|) + Q * (|k| * |r|) := by ring
    _ ≤ _ := by gcongr

/-- Coefficients used at a given site cannot exceed the total of all
path coefficients, even if that site is present for every path. -/
lemma coefficients {I V : Type*} [Fintype I] [Fintype V] (a : I → ℝ) (Y : I → Finset V)
    (ha : ∀ i, 0 ≤ a i) {m : ℕ} (hm : ∀ i, (Y i).card ≤ m) :
    let w := fun y => ∑ i, if y ∈ Y i then a i else 0
    (∀ y, w y ≤ ∑ i, a i) ∧ (∑ y, w y) ≤ m * ∑ i, a i := by
  dsimp only
  constructor
  · intro y
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact ha i
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm i) (ha i)

/-- All mandatory entries are one. The full cost is dominated by
twice the resulting weight, including the overlapping contributions. -/
theorem cap {V : Type*} [Fintype V] (mandatory : Finset V) (a : V → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, a y ≤ 1) :
    let w := fun y => if y ∈ mandatory then 1 else a y
    (∀ y, 0 ≤ w y ∧ w y ≤ 1 ∧
      (if y ∈ mandatory then 1 else 0) + a y ≤ 2 * w y) ∧
    (∑ y, w y) ≤ mandatory.card + ∑ y, a y := by
  dsimp only
  constructor
  · intro y
    split <;> constructor <;> first | constructor <;> linarith [ha y, hb y] | linarith [ha y, hb y]
  · have hid : (∑ y, if y ∈ mandatory then (1:ℝ) else 0) = mandatory.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
    rw [← hid, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    split <;> linarith [ha y]

end PaperB.Weights

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype C]

def changeAt (f : G.State C → ℝ) (x : V) (a : C) (s : G.State C) :=
  f (G.paint x s a) - f s

/-- A comparison at all four corners of two legal changes implies
the pointwise estimate on the difference of squares in §18. -/
theorem corners (f Ψ : G.State C → ℝ) {x y : V} {a b : C} {s : G.State C}
    (far : y ∉ insert x (G.nb x)) (ha : a ∈ G.legal x s) (hb : b ∈ G.legal y s)
    {Q : ℝ} (hq : 0 ≤ Q) (h₁ : Q ≤ Ψ s) (h₂ : Q ≤ Ψ (G.paint x s a))
    (h₃ : Q ≤ Ψ (G.paint y s b)) (h₄ : Q ≤ Ψ (G.paint x (G.paint y s b) a)) :
    let H := G.changeAt f x a
    let P := G.changeAt f y b
    let sx := G.paint x s a
    let sy := G.paint y s b
    Q * |H s ^ 2 - H sy ^ 2| ≤ Ψ s * (|H s| * |P s|) + Ψ sx * (|H s| * |P sx|) +
      Ψ sy * (|H sy| * |P s|) + Ψ (G.paint x sy a) * (|H sy| * |P sx|) := by
  dsimp only
  apply Weights.four hq h₁ h₂ h₃ h₄
  obtain ⟨hne,hn⟩ := not_or.mp (mt mem_insert.mpr far)
  unfold changeAt
  rw [G.paint_comm hne hn ha hb]
  ring

#print axioms corners
#print axioms Weights.cap
#print axioms Weights.coefficients
end PaperB.Network
