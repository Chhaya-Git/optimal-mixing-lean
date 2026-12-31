module
public import Exposure50Replay

@[expose] public section

/-! From an ordinary lower cut estimate to the number of columns
with fewer than two thirds of their expected neighbours in a row set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Frame45 AtomBudget50 Usage50
namespace CutsC50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {S T : Finset V} {q : ℕ} {K ℓ D R : ℝ}

def count (G : Network V) (S : Finset V) (y : V) : ℝ := ((G.nb y ∩ S).card : ℝ)

def edges (G : Network V) (S T : Finset V) := ∑ y ∈ T, count G S y

def Lower (G : Network V) (ℓ D : ℝ) :=
  ∀ S T : Finset V,
    3 * exp ℓ * S.card * T.card ≤ 4 * Fintype.card V * edges G S T +
      4 * D * ℓ * Fintype.card V * (S.card + (T.card:ℝ))

def small (G : Network V) (ℓ : ℝ) (S : Finset V) :=
  univ.filter fun y =>
    3 * Fintype.card V * count G S y < 2 * exp ℓ * S.card

lemma restricted (G : Network V) (ℓ : ℝ) (S : Finset V) :
    3 * Fintype.card V * edges G S (small G ℓ S) ≤
      2 * exp ℓ * S.card * (small G ℓ S).card := by
  rw [edges,mul_sum]
  exact (sum_le_sum fun _ hy => (mem_filter.mp hy).2.le).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem few (hc : Lower G ℓ D)
    (hS : 32 * D * ℓ * Fintype.card V < exp ℓ * S.card) (hs : 0 < (S.card:ℝ)) :
    exp ℓ * (small G ℓ S).card ≤ 32 * D * ℓ * Fintype.card V := by
  by_contra! ht
  have h₁ := mul_le_mul_of_nonneg_right hS.le (Nat.cast_nonneg (α:=ℝ) (small G ℓ S).card)
  have h₂ := mul_lt_mul_of_pos_right ht hs
  linarith only [h₁,h₂,hc S (small G ℓ S),restricted G ℓ S,
    show 0 ≤ exp ℓ * S.card * (small G ℓ S).card by positivity]

end CutsC50
#print axioms CutsC50.few
