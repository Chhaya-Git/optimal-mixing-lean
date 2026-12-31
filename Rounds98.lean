module
public import BatchBudget98

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real

variable {V : Type*} {G : Network V} {p : ℝ} {S : Finset V}

/-- Active vertices after the indicated number of degree rounds. -/
def rounds98 (G : Network V) (p : ℝ) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | i+1 => remainder G p (rounds98 G p S i)

theorem rounds98_zero (G : Network V) (p : ℝ) (S : Finset V) :
    rounds98 G p S 0 = S := rfl

theorem rounds98_succ (G : Network V) (p : ℝ) (S : Finset V) (i : ℕ) :
    rounds98 G p S (i+1) = remainder G p (rounds98 G p S i) := rfl

theorem rounds98_sub (G : Network V) (p : ℝ) (S : Finset V) (i : ℕ) :
    rounds98 G p S (i+1) ⊆ rounds98 G p S i :=
  filter_subset _ _

theorem rounds98_nested {i j : ℕ} (h : i ≤ j) :
    rounds98 G p S j ⊆ rounds98 G p S i := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact Subset.trans (rounds98_sub _ _ _ j) ih

/-- Neighbour counts are evaluated before any deletion in this round. -/
theorem rounds98_deleted {i : ℕ} {x : V}
    (hx : x ∈ rounds98 G p S i \ rounds98 G p S (i+1)) :
    ((G.nb x ∩ rounds98 G p S i).card:ℝ) ≤ p/2 := by
  obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => hout (mem_filter.mpr ⟨hx,h⟩)

variable [Fintype V] [Nonempty V] {d ℓ : ℝ}

/-- The initial size bound supplies the same centred-adjacency
estimate on every later subset. -/
theorem rounds98_step (hc : Centred45.residual G d)
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hp : d/(4*ℓ) ≤ p)
    (S : Finset V) (hS : (S.card:ℝ) ≤ Fintype.card V/ℓ^10)
    (U : Finset V) (hu : U ⊆ S) :
    ((remainder G p U).card:ℝ) ≤ (1600*d/p^2)*U.card := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hp₀ := lt_of_lt_of_le (by positivity : 0 < d/(4*ℓ)) hp
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsmall : d/Fintype.card V*U.card ≤ p/4 := by
    calc
      _ ≤ d/Fintype.card V*(Fintype.card V/ℓ^10) :=
        mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr (card_le_card hu)).trans hS) (by positivity)
      _ = d/ℓ^10 := by field_simp
      _ ≤ d/(4*ℓ)/4 := by
        field_simp
        linarith only [hl,le_self_pow₀ hl₁ (by decide : 9 ≠ 0)]
      _ ≤ p/4 := by gcongr
  exact (peel97 hc hd₀ hp₀ U hsmall).trans_eq (by ring)

theorem rounds98_bound (hc : Centred45.residual G d)
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hp : d/(4*ℓ) ≤ p)
    (S : Finset V) (hS : (S.card:ℝ) ≤ Fintype.card V/ℓ^10) (i : ℕ) :
    ((rounds98 G p S i).card:ℝ) ≤ (1600*d/p^2)^i*S.card := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  induction i with
  | zero => simp [rounds98_zero]
  | succ i ih =>
    have hu : rounds98 G p S i ⊆ S := rounds98_nested (i := 0) (Nat.zero_le i)
    rw [rounds98_succ, pow_succ', mul_assoc]
    exact (rounds98_step hc hd hl hp S hS _ hu).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-- After ten rounds only the serial remainder is left. -/
theorem rounds98_ten (hc : Centred45.residual G d)
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hp : d/(4*ℓ) ≤ p)
    (S : Finset V) (hS : (S.card:ℝ) ≤ Fintype.card V/ℓ^10) :
    ((rounds98 G p S 10).card:ℝ) ≤ Fintype.card V/d^9 := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  apply (rounds98_bound hc hd hl hp S hS 10).trans
  exact (mul_le_mul (batch_rounds_palette98 hd hl hp)
    (Nat.cast_le.mpr (card_le_univ S)) (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end PaperB.Clear97
#print axioms PaperB.Clear97.rounds98_zero
#print axioms PaperB.Clear97.rounds98_succ
#print axioms PaperB.Clear97.rounds98_sub
#print axioms PaperB.Clear97.rounds98_nested
#print axioms PaperB.Clear97.rounds98_deleted
#print axioms PaperB.Clear97.rounds98_step
#print axioms PaperB.Clear97.rounds98_bound
#print axioms PaperB.Clear97.rounds98_ten
