module
public import Scaled118
public import Period118

@[expose] public section

/-! First and second moments of a single balanced count on the uniform pairing. The normalized moments differ from two independent-decoration return expectations by less than any fixed inverse power, eventually. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ}

def moment118 {V J : Type} [Fintype V] (e : J × Bool ≃ V × Fin d)
    (q : ℕ) (ε : ℝ) (k : ℕ) :=
  (∑ σ : Equiv.Perm (V × Fin d), (balancedCount118 e σ q ε)^k) /
    Fintype.card (Equiv.Perm (V × Fin d))

theorem moments118 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * |exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 -
        localMean118 V J oneN117 (mOne117 q) (oneμ118 d q)| < η ∧
      (n:ℝ)^k * |exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 -
        localMean118 V J twoN117 (mTwo117 q) (twoμ118 d q)| < η := by
  obtain ⟨δ,hδ,ht⟩ := reduce118 hq hl hb hs
  have hd : q-1 ≤ d := by have := spare114 hq hl hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₀,hn⟩ := ht ε he hεδ k η hη
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  have h := hn V J e hV
  dsimp only at h ⊢
  rw [first_moment118,square_moment118] at h
  rw [←scaled_one118 e hq hd,←scaled_two118 e hq hd,←mul_sub,←mul_sub]
  simp only [abs_mul,abs_of_pos (exp_pos _),←mul_assoc,moment118,pow_one]
  simpa only [←mul_assoc] using h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.moments118
