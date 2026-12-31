module
public import SquareMomentBase118

@[expose] public section

/-! Count ordered pairs by squaring at each fixed ordering, before
averaging over the pairings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 400000

variable {V J : Type} [Fintype V] {d q : ℕ}
variable (e : J × Bool ≃ V × Fin d) (σ : Equiv.Perm (V × Fin d))

private def zip118 (V : Type) (q : ℕ) :
    ((V → Fin q) × (V → Fin q)) ≃ (V → Cell q) where
  toFun z v := (z.1 v,z.2 v)
  invFun c := (fun v => (c v).1,fun v => (c v).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem square_count118 (q : ℕ) (ε : ℝ) :
    ((univ.filter fun c : V → Cell q =>
      decorate115 e σ c ∈ pairedSet115 V d q (balancedTwo118 d q ε)).card:ℝ) =
    (balancedCount118 e σ q ε)^2 := by
  rw [balancedCount118,←sum_boole,←sum_boole,←Equiv.sum_comp (zip118 V q),
    Fintype.sum_prod_type,sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hxy : decorate115 e σ (zip118 V q (x,y)) ∈ pairedSet115 V d q (balancedTwo118 d q ε) ↔
      decorate115 e σ x ∈ singleSet115 V d q (balancedOne118 d q ε) ∧
      decorate115 e σ y ∈ singleSet115 V d q (balancedOne118 d q ε) :=
    balanced_pair118 e σ (zip118 V q (x,y)) ε
  by_cases hx : decorate115 e σ x ∈ singleSet115 V d q (balancedOne118 d q ε) <;>
    simp [hxy,hx]

private theorem by_decorations118 {A : Type} [Fintype A] [DecidableEq A]
    (s : Finset (V → A × (Fin d → A))) :
    pairMean115 e s = (∑ τ : Equiv.Perm (V × Fin d),
      ((univ.filter fun c : V → A => decorate115 e τ c ∈ s).card:ℝ)) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  unfold pairMean115
  refine congrArg (fun x : ℝ => x / Fintype.card (Equiv.Perm (V × Fin d))) ?_
  refine sum_congr rfl fun τ _ => ?_
  refine congrArg (fun t : Finset (V → A) => (t.card:ℝ)) ?_
  ext c
  simp only [mem_filter]

theorem first_moment118 (q : ℕ) (ε : ℝ) :
    pairMean115 e (singleSet115 V d q (balancedOne118 d q ε)) =
      (∑ σ : Equiv.Perm (V × Fin d), balancedCount118 e σ q ε) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  exact by_decorations118 e (singleSet115 V d q (balancedOne118 d q ε))

theorem square_moment118 (q : ℕ) (ε : ℝ) :
    pairMean115 e (pairedSet115 V d q (balancedTwo118 d q ε)) =
      (∑ σ : Equiv.Perm (V × Fin d), (balancedCount118 e σ q ε)^2) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  rw [by_decorations118]
  refine congrArg (fun x : ℝ => x / Fintype.card (Equiv.Perm (V × Fin d))) ?_
  exact sum_congr rfl fun τ _ => square_count118 e τ q ε

end PaperB.Overlap107
#print axioms PaperB.Overlap107.square_count118
#print axioms PaperB.Overlap107.first_moment118
#print axioms PaperB.Overlap107.square_moment118
