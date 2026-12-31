module
public import Scale48

@[expose] public section

/-! Scale the earlier contraction estimate using the improved level sizes.
The bound ρ = 500 sqrt(d) / D is independent of the colouring. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Boundary44 Spectral45 Stationary45
namespace Rate48
set_option maxHeartbeats 1200000

def rho (ℓ : ℝ) : ℝ := 500 * Real.sqrt (exp ℓ) / Size45.D ℓ

lemma nn (ℓ : ℝ) : 0 ≤ rho ℓ := by unfold rho; positivity

lemma half {ℓ n : ℝ} (hl : 10^36 ≤ ℓ) (hn : exp ℓ ^ 6 ≤ n) : rho ℓ ≤ 1/2 := by
  have hD := (Resolve45.constants hl).2.1
  have h := (Margin45.margins hl hn).1
  rw [rho, div_le_iff₀ hD]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (exp_pos _).le]
  linarith

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} (H : Frame G L ℓ K)
include H

theorem contract (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ))
    (s : LState G L) (hs : ¬ many G L ℓ s) (f : V → ℝ) :
    (∑ x, (∑ y, Resolve45.kernel G L ℓ s x y * f y)^2) ≤
      rho ℓ ^ 2 * ∑ x, (f x)^2 := by
  let d := exp ℓ
  let T := fun x => Centre45.region G L ℓ x s
  let k := 1000 * Real.sqrt d
  let D := (Size45.D ℓ:ℝ)
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  have hk : 0 < k := by positivity
  have hbnd : 10^6 * d ≤ k^2 := by
    rw [show k = 1000 * Real.sqrt d by rfl, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hs' : 100 * d * ((univ.filter T).card : ℝ) ≤ k * Fintype.card V := by
    have hsmall : d * ((univ.filter T).card : ℝ) ≤ 5 * Fintype.card V :=
      Scale48.small _ ℓ H.min hn hb (le_of_not_gt hs)
    have hd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by linarith : 1 ≤ exp ℓ)
    have hk1 : 500 ≤ k := by unfold k; linarith
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (Fintype.card V))]
  let M := Lw G.nb T k ((d^3)⁻¹)
  have hscl (x y) : Resolve45.kernel G L ℓ s x y = (k/D) * M x y := by
    change 8 / D * _ * _ = k/D * (8/k * _ * _)
    field_simp
    unfold T d
    ring
  have hraw : 4 * ∑ x, (∑ y, M x y * f y)^2 ≤ ∑ x, (f x)^2 :=
    Spectral45.contract G T d k hd hk hbnd hs' hb f
  have he : (k/D)^2 = rho ℓ ^ 2 * 4 := by unfold k D d rho; ring
  simp_rw [hscl, mul_assoc, ← mul_sum, mul_pow, ← mul_sum, he]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hraw (sq_nonneg _)

end Rate48
#print axioms Rate48.contract
