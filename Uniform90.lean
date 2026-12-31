module
public import Lift90
public import Scalar90
public import Release90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real SlotsBF50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
  {d M : ℕ} (c : V → α) (blank : α) (F Y : Finset V) (R : V → Finset α)

/-- The probability cost of properness, valid also for edges with
two exterior endpoints. M is the number of edges. -/
def properCost (M : ℕ) :=
  exp (budget (α × Bool × Bool) M) *
    (1 - (1 - fractionOf (exterior c blank))^2 / ((Fintype.card α : ℝ)-1))^M

theorem uniform_lift (P : Network V → Prop) {L K : ℝ} (hk : 0 ≤ K)
    (hd : 0 < d) (h : Fintype.card V*d = 2*M) (hn : 4*(d+1) ≤ Fintype.card V)
    (ha : 2 ≤ Fintype.card α)
    (proper : ∀ G, P G → ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (score : ∀ G, P G → exp (-L) ≤ ∏ x ∈ Y, vertexScore G c F R x)
    (upper : ∀ G : Network V, (∀ x, (G.nb x).card = d) → P G → scoreProduct G d c F Y R ≤ K) :
    EnsembleY50.uniform d P ≤ exp (4*(d:ℝ)^2+L) * (properCost c blank M * K) := by
  have hm : 0 < M := by have hx := Nat.mul_pos (Fintype.card_pos (α:=V)) hd; omega
  have he := lift_deals (M:=M) c blank F Y R P (exp_pos (-L)) hk proper score upper
  have hp := proper_profile_upper c blank F Y h hm ha
  have hg := SimpleBM50.conditioning hd h hn P
  have hh := ((mul_le_mul_of_nonneg_right hg (exp_pos (-L)).le).trans he).trans
    (mul_le_mul_of_nonneg_right hp hk)
  rw [mul_comm (exp _), mul_assoc _ (exp _) (exp _),← exp_add] at hh
  rw [← div_le_iff₀' (exp_pos _),div_eq_mul_inv,← exp_neg,neg_add,← neg_mul]
  exact hh

end PaperB.Penalty87
#print axioms PaperB.Penalty87.uniform_lift
