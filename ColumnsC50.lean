module
public import CutsC50

@[expose] public section

/-! Capped fractional mass on the exceptional columns and
a deterministic comparison of the two weighted sums. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Frame45 AtomBudget50 Usage50
namespace ColumnsC50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {S T : Finset V} {q : ℕ} {K ℓ D R : ℝ}

open CutsC50

variable {p : V → ℝ}

lemma identity (G : Network V) (S : Finset V) (p : V → ℝ) :
    (∑ y, count G S y * p y) = ∑ v ∈ S, ∑ y ∈ G.nb v, p y := by
  have h (y : V) : count G S y * p y = ∑ v ∈ S, if y ∈ G.nb v then p y else 0 := by
    have hs : S.filter (fun v => y ∈ G.nb v) = G.nb y ∩ S := by
      ext v
      simp [G.sym y v,and_comm]
    rw [← sum_filter,hs,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [← sum_filter]; simp

lemma mass (hc : Lower G ℓ D) (hl : 0 < ℓ)
    (hS : 32 * D * ℓ * Fintype.card V < exp ℓ * S.card) (hs : 0 < (S.card:ℝ))
    (hr : 0 ≤ R) (hR : 32 * D * R ≤ log ℓ) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ R / ℓ) :
    exp ℓ * (∑ y ∈ small G ℓ S, p y) ≤ log ℓ * Fintype.card V := by
  have he := sum_le_sum (s:=small G ℓ S) fun y _ => (hp y).2
  rw [sum_const,nsmul_eq_mul] at he
  refine le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le) ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (few hc hS hs) (div_nonneg hr hl.le)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  field_simp
  convert h₁ using 1 <;> ring

lemma weighted (G : Network V) (S : Finset V) (ℓ : ℝ) (hp : ∀ y, 0 ≤ p y) :
    2 * exp ℓ * S.card * (∑ y, p y) ≤
      3 * Fintype.card V * (∑ v ∈ S, ∑ y ∈ G.nb v, p y) +
      2 * exp ℓ * S.card * (∑ y ∈ small G ℓ S, p y) := by
  rw [← identity,small,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · exact le_add_of_nonneg_left (by unfold count; have := hp y; positivity)
  rw [mul_zero,add_zero,← mul_assoc (3 * _)]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hp y)

end ColumnsC50
#print axioms ColumnsC50.identity
#print axioms ColumnsC50.mass
#print axioms ColumnsC50.weighted
