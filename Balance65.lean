module
public import Graph64

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}

lemma sym_remove (g : Directed G N D h) (f : V → V → ℝ) :
    edges G f - edges N f = ∑ x, ∑ y ∈ D x, (f x y + f y x) := by
  have c := Trim59.remove g (fun x y => f x y + f y x) (fun _ _ => add_comm _ _)
  have eq (A : Network V) :
      edges A (fun x y => f x y + f y x) = 2 * edges A f := by
    rw [two_mul]
    conv_rhs => rhs; rw [←rev]
    simp [edges,sum_add_distrib]
  rw [eq,eq] at c
  simp only [sum_neg_distrib] at c
  linarith

def incid (S : Finset V) (y : V → ℝ) (x z : V) : ℝ :=
  if x ∈ S then y z else 0

lemma eval (G : Network V) (S : Finset V) (y : V → ℝ) :
    edges G (incid S y) = ∑ x ∈ S, ∑ z ∈ G.nb x, y z := by
  simp [edges,incid]

lemma loss (g : Directed G N D h) (S : Finset V) {y : V → ℝ}
    (hy : ∀ z, 0 ≤ y z) (hy' : ∀ z, y z ≤ 1) :
    |(∑ x ∈ S, ∑ z ∈ G.nb x, y z) - (∑ x ∈ S, ∑ z ∈ N.nb x, y z)| ≤
      h * (S.card + ∑ z, y z) := by
  rw [←eval,←eval,sym_remove g,abs_of_nonneg]
  · let f := fun x => (if x ∈ S then (1:ℝ) else 0) + y x
    have a : (∑ x, f x) = S.card + ∑ z, y z := by simp [f,sum_add_distrib]
    rw [←a,mul_sum]
    refine sum_le_sum fun x _ => le_trans (b:=∑ _z ∈ D x, f x) (sum_le_sum fun z _ => ?_) ?_
    · have u : incid S y x z ≤ if x ∈ S then 1 else 0 := by
        unfold incid; split <;> simp [hy']
      exact add_le_add u (by simp [incid];split <;> simp [hy])
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (g.cap x) (by unfold f; split <;> linarith [hy x])
  exact sum_nonneg fun x _ => sum_nonneg fun z _ =>
    add_nonneg (ite_nonneg (hy z) le_rfl) (ite_nonneg (hy x) le_rfl)

theorem transfer (g : Directed G N D h) (hc : Cuts G r R) : Cuts N r (R+h) := by
  intro S y hy hy'
  have h₁ := hc S y hy hy'
  have h₂ := loss g S hy hy'
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Stable65
