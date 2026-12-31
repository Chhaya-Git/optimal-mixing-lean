module
public import TransferC50

@[expose] public section

/-! The indicator case of the integer cut estimate suffices. The
two vertex sets may intersect. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Frame45 AtomBudget50 Usage50
namespace IntegerC50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {S T : Finset V} {q : ℕ} {K ℓ D R : ℝ}

open CutsC50

def Pair (G : Network V) (ℓ D : ℝ) :=
  ∀ S T : Finset V,
    let μ := exp ℓ * S.card * T.card / (Fintype.card V:ℝ)
    let b := ℓ * (S.card + (T.card:ℝ))
    |edges G S T - μ| ≤ D * (√(μ*b) + b)

lemma tangent {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (D : ℝ) :
    D * (√(u*b) + b) ≤ u / 4 + (D^2+D)*b := by
  rw [Real.sqrt_mul hu]
  have h₁ := sq_nonneg (√u/2-D*√b)
  linarith only [h₁,Real.sq_sqrt hu,congrArg (fun t => D^2*t) (Real.sq_sqrt hb)]

variable [Nonempty V]

lemma lower (h : Pair G ℓ D) (hl : 0 < ℓ) : Lower G ℓ (D^2+D) := by
  intro S T
  let u := exp ℓ * S.card * T.card / (Fintype.card V:ℝ)
  let b := ℓ * (S.card + (T.card:ℝ))
  have ht := (neg_le_abs (edges G S T-u)).trans ((h S T).trans
    (tangent (by dsimp [u]; positivity : 0 ≤ u) (by dsimp [b]; positivity : 0 ≤ b) D))
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  dsimp [u,b] at ht
  field_simp at ht
  linarith only [ht]

theorem cut (hq : 0 < q) (hl : 1 < ℓ) (hr : 0 ≤ R)
    (hd : Pair G ℓ D) (h₁ : 32 * (D^2+D) * R ≤ log ℓ)
    (h₂ : 3200000 * (D^2+D) * (cap R)^2 * q ≤ exp ℓ) :
    Column50.Cut G q R ℓ :=
  TransferC50.cut hq hl hr (lower hd (by linarith)) h₁ h₂

end IntegerC50
#print axioms IntegerC50.lower
#print axioms IntegerC50.cut
