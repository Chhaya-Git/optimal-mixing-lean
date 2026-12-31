module
public import TailP50

@[expose] public section

/-! The centred operator estimate for two indicator functions, with arbitrary overlap. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace SpectralP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

theorem pairing (h : Centred45.residual G p) (A B : Finset V) :
    (edges G A B - p/Fintype.card V*A.card*B.card)^2 ≤
    100*p*A.card*B.card := by
  have hm : ∑ y : V, ind (y ∈ A) = (A.card:ℝ) := by
    simpa [Rare44.mass] using (mass_eq_card (fun y => y ∈ A))
  have hi : ∀ y : V, ind (y ∈ A)^2 = ind (y ∈ A) := by
    intro y
    by_cases hy : y ∈ A <;> simp [hy,ind]
  have hs := h (fun y => ind (y ∈ A))
  simp only [hm,hi,← MultiplicityP50.count] at hs
  let f : V → ℝ := fun x => CutsC50.count G A x - p/Fintype.card V*A.card
  have he : ∑ x ∈ B, (1:ℝ)*f x = edges G A B - p/Fintype.card V*A.card*B.card := by
    simp only [one_mul,f,edges,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hb : ∑ x ∈ B, f x ^ 2 ≤ 100*p*A.card :=
    (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hs
  rw [← he]
  refine (sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f).trans ?_
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm _ (B.card:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end SpectralP50
#print axioms SpectralP50.pairing
