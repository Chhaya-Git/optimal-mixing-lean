module
public import ReduceB50

@[expose] public section

/-! The low second moment pays a vanishing fraction of the move
energy. The coarse tail may be supplied at any accuracy. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace ApplyB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open ReduceB50 BulkB50 Moves49
variable {κ δ : ℝ} (D : Hyp G A L P R ℓ W T K)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hr : ∀ x i, regular G (mark G L x i) ℓ x)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include D hban hr hκ hk hδ hm

theorem joint :
    lost (κ*ℓ) P R ℓ T f ≤ weighted (κ*ℓ) P ℓ f + (2/ℓ) * Rates49.energy (κ*ℓ) f := by
  have H := D.frame
  have hu := (Bound50.scale H hκ).1
  have hp : 0 ≤ κ*ℓ := by linarith only [hu]
  have hu' : κ*ℓ ≤ ℓ^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hk H.pos.le
  have ht := ReduceB50.aggregate D hban hr hu f
  have hd := Coarse50.full H hκ f
  have h' : Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (δ+exp ℓ) * Rates49.energy (κ*ℓ) f := by linarith only [hd,hm]
  have h1 := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ 8*exp ℓ*(2*(κ*ℓ)) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (MarginB50.price H.min D.size hp hu' hδ)
    (Graph49.energy_nn (κ*ℓ) f)
  have h3 := (MarginS50.values H.min D.size).1
  apply le_of_mul_le_mul_left _ h3
  rw [div_mul_eq_mul_div,mul_div_assoc] at h2
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [ht,h1,h2]

theorem marked (he : weighted (κ*ℓ) P ℓ f ≤ 1/256 * Rates49.energy (κ*ℓ) f) :
    ReduceS50.weighted (κ*ℓ) P ℓ f ≤ 1/128 * Rates49.energy (κ*ℓ) f := by
  refine (ReduceB50.cmp D.frame.min D.right _ _ R f).trans
    ((joint D hban hr hκ hk f hδ hm).trans ?_)
  have h1 : 2/ℓ ≤ 1/256 := by rw [div_le_iff₀ D.frame.pos]; linarith [D.frame.min]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)]

end ApplyB50
#print axioms ApplyB50.joint
#print axioms ApplyB50.marked
