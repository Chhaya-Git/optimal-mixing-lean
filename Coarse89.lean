module
public import Block89
public import Test89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real HistBE50 ModeBE50
variable {I J A V α : Type*} [Fintype I] [Fintype J] [Fintype A]
    [Fintype V] [Fintype α] [DecidableEq α] {d : ℕ}

def coarseLaw (p : I → ℝ) (proj : I → A) (a : A) :=
  ∑ i, if proj i = a then p i else 0

/-- Project the independent draws only after the full histogram price
has been charged. This permits extra target bits in the table. -/
theorem project_iid (p : I → ℝ) (proj : I → A) (F : (J → A) → ℝ) :
    DrawO50.E p (fun w => F (proj ∘ w)) = DrawO50.E (coarseLaw p proj) F := by
  have eq (w : J → A) : DrawO50.weight (coarseLaw p proj) w =
      ∑ g : J → I, if proj ∘ g = w then DrawO50.weight p g else 0 := by
    unfold DrawO50.weight coarseLaw
    rw [← DrawO50.factor (fun j i => if proj i = w j then p i else 0)]
    apply sum_congr rfl
    intro g _
    rw [Fintype.prod_ite_zero]
    simp only [funext_iff,Function.comp_apply]
  unfold DrawO50.E
  simp only [eq,sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  simp

theorem histogram_test_upper {f : I → ℕ}
    (hf : ∑ i, f i = Fintype.card (V × Fin d))
    (hn : 0 < Fintype.card (V × Fin d))
    (proj : I → α × Bool) (p u : α → ℝ) (R : V → Finset α)
    (hp : coarseLaw (empirical f (Fintype.card (V × Fin d))) proj = markedProb p u) :
    (∑ g ∈ slice (V × Fin d) f, ∏ v, wordScore (R v) (fun j => proj (g (v,j)))) /
      (slice (V × Fin d) f).card ≤ exp (price I (Fintype.card (V × Fin d))) *
        ∏ v, tiltedHit p u d (R v) := by
  have h := histogram_vertex_upper hf hn
    (fun v w => wordScore (R v) (proj ∘ w)) (fun _ _ => wordScore_nonneg _ _)
  simp only [project_iid, hp, wordScore_expect] at h
  exact h

end PaperB.Penalty87
#print axioms PaperB.Penalty87.project_iid
#print axioms PaperB.Penalty87.histogram_test_upper
