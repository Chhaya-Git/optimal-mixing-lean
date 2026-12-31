module
public import Weight55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

namespace Cube
variable {S : Finset V} {x : V} (a : V → ℝ) (F : Finset V → ℝ)
def mass (I : Finset V) := ∏ y ∈ I, a y
def avg (S : Finset V) := ∑ I ∈ S.powerset, mass a I * F I
def Z (S : Finset V) := avg a (fun _ => 1) S
def var (S : Finset V) := Z a S * avg a (fun I => F I^2) S - avg a F S ^ 2
def D (S : Finset V) := avg a (fun I => ∑ v ∈ S \ I, a v * (F I - F (insert v I))^2) S
def plus (x : V) (I : Finset V) := F (insert x I)

omit [Fintype V] in
lemma nn (ha : ∀ x, 0 ≤ a x) (I : Finset V) : 0 ≤ mass a I :=
  prod_nonneg fun i _ => ha i

omit [Fintype V] in
lemma first (hx : x ∉ S) :
    avg a F (insert x S) = avg a F S + a x * avg a (plus F x) S := by
  unfold avg
  rw [sum_powerset_insert hx,mul_sum]
  congr 1
  refine sum_congr rfl fun I hI => ?_
  rw [mass,prod_insert (show x ∉ I from fun h => hx (mem_powerset.mp hI h)),mul_assoc]
  rfl

omit [Fintype V] in
lemma size (hx : x ∉ S) : Z a (insert x S) = (1+a x)*Z a S := by
  rw [Z,first _ _ hx,add_mul,one_mul]
  rfl

omit [Fintype V] in
lemma second (hx : x ∉ S) :
    var a F (insert x S) = (1+a x)*(var a F S + a x * var a (plus F x) S) +
      a x * (avg a F S - avg a (plus F x) S)^2 := by
  rw [var,size a hx, first _ _ hx,first _ _ hx,var,var]
  unfold plus
  ring

omit [Fintype V] in
lemma deriv (hx : x ∉ S) :
    D a F (insert x S) = D a F S + a x * D a (plus F x) S +
      a x * avg a (fun I => (F I - plus F x I)^2) S := by
  unfold D
  rw [first _ _ hx]
  unfold avg
  rw [mul_sum (a := a x),mul_sum (a := a x),← sum_add_distrib,← sum_add_distrib,
    mul_sum (a := a x),← sum_add_distrib]
  refine sum_congr rfl fun I hI => ?_
  have hi : x ∉ I := fun h => hx (mem_powerset.mp hI h)
  have he : x ∉ S \ I := fun h => hx (mem_sdiff.mp h).1
  have hh : ∑ v ∈ S \ I, a v * (F (insert x I) - F (insert v (insert x I)))^2 =
      ∑ v ∈ S \ I, a v * (plus F x I - plus F x (insert v I))^2 := by
    refine sum_congr rfl fun v _ => ?_
    rw [insert_comm v x]
    rfl
  simp only [plus] at hh ⊢
  rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem he,insert_sdiff_of_notMem _ hi,
    sum_insert he,hh]
  ring

end Cube
end Rows55
