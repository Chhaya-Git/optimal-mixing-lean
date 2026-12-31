module
public import GeometryG50

@[expose] public section

/-! Build the full-list frame from the numerical window and the unicyclic event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace FrameG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open ChooseH50 GeometryG50 InputsK50
variable {K R p s c : ℝ} {M k₀ : ℕ}

lemma price : (10:ℝ)^30 ≤ exp 1500 := by
  have he : (100:ℝ) ≤ exp 100 := by linarith [add_one_le_exp 100]
  have ht := pow_le_pow_left₀ (by norm_num) he 15
  rw [← exp_nat_mul] at ht
  norm_num at ht ⊢
  exact ht

lemma size (hK : 1 ≤ K) (hR : 1 ≤ R) :
    10^10*(3*Frame45.B*K)^2 ≤ cap K R := by
  have hp : 0 < K := by linarith
  have he : 10^30*(exp 400)^2*K ≤ exp (6*gap K R+3) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right price (sq_nonneg (exp 400))) hp.le) ?_
    rw [show exp 1500 * exp 400 ^ 2 * K =
        exp 1500 * (exp 400*exp 400) * exp (log K) by rw [exp_log hp,pow_two],
      ← exp_add,← exp_add,← exp_add,exp_le_exp,gap]
    linarith [log_nonneg hK]
  unfold Frame45.B cap
  linarith only [mul_le_mul_of_nonneg_left he hp.le,show 0 ≤ (exp 400)^2*K^2 by positivity]

lemma large (hK : 1 ≤ K) (hR : 1 ≤ R) :
    10^12*Frame45.B ≤ cap K R := by
  have hb : 10^8 ≤ Frame45.B := by
    unfold Frame45.B
    linarith [add_one_le_exp 400]
  have hk : Frame45.B ≤ Frame45.B*K := le_mul_of_one_le_right (by linarith) hK
  have hs := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ Frame45.B)
  linarith only [size hK hR,hs,hb,pow_le_pow_left₀ (by linarith) hk 2]

variable {C : Type*} [Fintype C]

theorem frame (D : Off (Fintype.card V) (Fintype.card C) M k₀ p ℓ s c)
    (hℓ : exp ℓ = (d:ℝ)) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hw : Fintype.card C * exp (-Frame45.ratio (Fintype.card C) ℓ) ≤ K*ℓ)
    (hc : cap K R ≤ ℓ) (reg : ∀ x, (G.nb x).card = d) (hu : unicyclic G) :
    Frame45.Frame G (fun _ => (univ:Finset C)) ℓ K := by
  refine ⟨D.min,(large hK hR).trans hc,(size hK hR).trans hc,hK,D.colors,D.window,hw,?_,hu,?_⟩
  · intro x
    rw [reg,hℓ]
  intro x
  simp [sq_nonneg]

end FrameG50
#print axioms FrameG50.frame
