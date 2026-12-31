module
public import CountQ50

@[expose] public section

/-! Probability of a poor-list witness for a fixed tested palette, uniformly over the ambient proper colourings. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace BoundQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open CountQ50 DiagonalQ50 TailQ50 DenominatorN50 ScatterQ50 WitnessQ50 EnsembleY50

def total (n d Q q k : ℕ) (u p b ℓ s : ℝ) :=
  n*(log Q + log 2 + 8 - (d:ℝ)*u^2/(2*q) - (p-allowance ℓ)*rate d q k s b) +
    (Q:ℝ)^2 * (1+2*log ((n:ℝ)*d+1))

variable {Q : ℕ}

lemma expand (hq : 0 < Q) (h : n*d = 2*m) :
    (Q:ℝ)^n * factor n d Q q k m u p b ℓ s =
    exp (total n d Q q k u p b ℓ s) * volume n d m := by
  have he : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h
  have h₀ : (Q:ℝ)^n = exp (n*log Q) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  have h₁ : (2:ℝ)^n = exp (n*log 2) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  have h₂ : ((n:ℝ)*d+1)^(Q^2) = exp ((Q:ℝ)^2*log ((n:ℝ)*d+1)) := by
    rw [← Nat.cast_pow,exp_nat_mul,exp_log (by positivity)]
  have h₃ : total n d Q q k u p b ℓ s =
      n*log Q + (Q:ℝ)^2*log ((n:ℝ)*d+1) + surcharge Q m q u + n*log 2 +
      -(rate d q k s b*((p-allowance ℓ)*n)) + 8*n := by
    rw [total,surcharge,PairL50.budget,← he,show (m:ℝ) = n*(d:ℝ)/2 by linarith]
    ring
  rw [factor,WeightedQ50.cost,h₀,h₁,h₂,h₃]
  simp only [exp_add]
  ring

theorem probability (H : Data (Fintype.card V) d ℓ) (hm : Even (Fintype.card V*d))
    (hu : 0 ≤ u) (hq : 1 < B.card) (hs : 0 ≤ s) (hr : 0 ≤ rate d B.card k s b) (p : ℝ) :
    uniform d (fun G : Network V => ∃ σ, event B σ d k u p b ℓ G) ≤
      exp (total (Fintype.card V) d (Fintype.card C) B.card k u p b ℓ s) := by
  obtain ⟨m,h⟩ := hm
  rw [← two_mul] at h
  have hv := Nat.cast_pos.mp H.hn
  have hd := Nat.cast_pos.mp H.hd
  have hm' : 0 < m := by have := Nat.mul_pos hv hd; omega
  have ht : 0 < volume (Fintype.card V) d m := by unfold volume; positivity
  have he := CountQ50.bound H h hm' hu hq hs hr p
  rw [expand (lt_trans (by decide : 0 < 1) (hq.trans_le (card_le_univ _))) h] at he
  exact le_of_mul_le_mul_right he ht

end BoundQ50
#print axioms BoundQ50.probability
