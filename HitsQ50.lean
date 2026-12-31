module
public import SourceQ50

@[expose] public section

/-! Excess empirical hit probabilities excess source colours imply a corresponding edge cut. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace HitsQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open PaletteQ50 LawL50 OrdersA50 SourceQ50

lemma scale (D : Table C) (B : Finset C) (i : C) :
    hit B (z D i) * freq D i = ∑ j ∈ B, (D i j:ℝ) := by
  by_cases hf : freq D i = 0
  · have he : ∀ j, D i j = 0 := by
      intro j
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=D i)
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hf.le)
    simp [hf,he]
  simp only [hit,z,ite_eq_right hf,← sum_div,div_mul_cancel₀ _ (by positivity : (freq D i:ℝ) ≠ 0)]

omit [Fintype C] in
lemma ordered (o : Ordered X d) (σ : V → C) (B : Finset C) (v : V) :
    (∑ j : Fin d, ind (labels σ o v j ∈ B)) =
      CutsC50.count o.1.1 (inside σ B) v := by
  rw [MultiplicityP50.count]
  let f := fun y : ↥(o.1.1.nb v) => ind (y.1 ∈ inside σ B)
  have he := Equiv.sum_comp (o.2 v) f
  simp only [f,SourceQ50.mem] at he
  refine he.trans ?_
  rw [← Finset.sum_attach (o.1.1.nb v)]
  exact sum_congr rfl fun x _ => by rw [SourceQ50.mem]

lemma pairing (o : Ordered X d) (σ : V → C) (A B : Finset C) :
    let D := matrix σ (labels σ o)
    (∑ i ∈ A, hit B (z D i)*freq D i) =
      CutsC50.edges o.1.1 (inside σ B) (inside σ A) := by
  intro D
  simp only [D,scale,SourceQ50.row]
  have he := grouped σ A d (fun e => ind (labels σ o e.1 e.2 ∈ B))
  exact he.trans (sum_congr rfl fun v _ => ordered o σ B v)

def excess (D : Table C) (B : Finset C) (b : ℝ) : Finset C :=
  univ.filter fun i => b < hit B (z D i)

lemma lower (o : Ordered X d) (σ : V → C) (B : Finset C) (b : ℝ) :
    let Y := inside σ (excess (matrix σ (labels σ o)) B b)
    b*(Y.card*d) ≤ CutsC50.edges o.1.1 (inside σ B) Y := by
  intro Y
  unfold Y
  rw [← pairing,← SourceQ50.marginal σ (labels σ o)]
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (mem_filter.mp hi).2.le (Nat.cast_nonneg _)

end HitsQ50
#print axioms HitsQ50.lower
