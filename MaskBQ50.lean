module
public import LinearBQ50
public import WeightedBP50

@[expose] public section

/-! Restrict the signed test to an arbitrary rectangle and move its variance cost to the left. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace MaskBQ50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r x D A B L z : ℝ}

open CodeBP50

def value (t : Bool × Fin k) := sign t.1*((t.2.val:ℝ)+1)

def encoded (s : V → Bool) (t : V → Bool × Fin k) (X Y : Finset V) (x : V) : Letter k :=
  (if x ∈ X then some (s x) else none, if x ∈ Y then some (t x) else none)

def testMatrix (G : Network V) (r : ℝ) (s : V → Bool) (t : V → Bool × Fin k) (x y : V) :=
  matrix G r x y * sign (s x)*value (t y) - r/k*value (t y)^2

variable (s : V → Bool) (t : V → Bool × Fin k) (X Y : Finset V)

omit [Fintype V] in
lemma first (x : V) :
    (left ∘ encoded s t X Y) x = if x ∈ X then sign (s x) else 0 := by
  by_cases h : x ∈ X <;> simp [encoded,left,h]

omit [Fintype V] in
lemma second (x : V) :
    (right ∘ encoded s t X Y) x = if x ∈ Y then value (t x) else 0 := by
  by_cases h : x ∈ Y <;> simp [encoded,right,h,value]

lemma support : WordsBP50.support (noneAt k) (encoded s t X Y) = X ∪ Y := by
  ext x
  by_cases h : x ∈ X <;> by_cases e : x ∈ Y <;>
    simp [encoded,WordsBP50.support,noneAt,h,e]

lemma costA : mass (left ∘ encoded s t X Y) = (X.card:ℝ) := by
  have ht (i : Bool) : |sign i|=1 := by cases i <;> simp [CodeBP50.sign]
  simp only [mass,first,apply_ite abs,ht,abs_zero,sum_boole]
  simp

lemma costB : energy (right ∘ encoded s t X Y) = ∑ y ∈ Y, value (t y)^2 := by
  unfold energy
  rw [← Fintype.sum_ite_mem Y (fun y => value (t y)^2)]
  exact sum_congr rfl fun y _ => by rw [second];split <;> simp

lemma mask (G : Network V) (r : ℝ) :
    form G r (left ∘ encoded s t X Y) (right ∘ encoded s t X Y) =
      ∑ i ∈ X, ∑ j ∈ Y, matrix G r i j * sign (s i)*value (t j) := by
  rw [form,← Fintype.sum_ite_mem X (fun i => ∑ j ∈ Y, matrix G r i j*sign (s i)*value (t j))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ X
  · rw [ite_eq_left h,← Fintype.sum_ite_mem Y (fun j => matrix G r i j*sign (s i)*value (t j))]
    refine sum_congr rfl fun j _ => ?_
    rw [first,second,ite_eq_left h]
    split <;> simp
  simp only [first,ite_eq_right h,mul_zero,zero_mul,sum_const_zero]

theorem rectangle (hl : 0 ≤ ℓ) (H : CodeBP50.test d k ℓ G) :
    ∑ i ∈ X, ∑ j ∈ Y, testMatrix G (d/(Fintype.card V:ℝ)) s t i j ≤
      512*k*ℓ*(X.card+(Y.card:ℝ)) := by
  have he := H (encoded s t X Y)
  rw [mask,costA,costB,support,cost] at he
  simp only [testMatrix,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have ht : ((X ∪ Y).card:ℝ) ≤ X.card+(Y.card:ℝ) := by exact_mod_cast card_union_le X Y
  linarith only [he,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 512*k*ℓ)]

end MaskBQ50
#print axioms MaskBQ50.rectangle
