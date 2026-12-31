module
public import ReduceS50

@[expose] public section

/-! Combining with the full square estimate pays the two empirical
tests from the prescribed second-moment range. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48
open Roots50 AtomBudget50 ObserveU50 HighU50 Column50 TestU50
namespace ApplyS50
set_option maxHeartbeats 2200000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K P R κ δ : ℝ}

theorem marked (H : Frame45.Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Induced G A) (hb : Centred45.residual A (exp ℓ))
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hi : Classes A ℓ)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
    (he : ReduceS50.weighted (κ*ℓ) P ℓ f ≤ 1/128 * Rates49.energy (κ*ℓ) f) :
    ReduceU50.weighted (κ*ℓ) R ℓ f ≤ 1/64 * Rates49.energy (κ*ℓ) f := by
  have hu := (Bound50.scale H hκ).1
  have hp : 0 ≤ κ*ℓ := by linarith only [hu]
  have hu' : κ*ℓ ≤ ℓ^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hk H.pos.le
  have ht := ReduceS50.aggregate H hP hpr hr hc h hb hn hi hban hu f
  have hd := Coarse50.full H hκ f
  have h' : Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (δ+exp ℓ) * Rates49.energy (κ*ℓ) f := by linarith only [hd,hm]
  have h1 := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ 4*exp ℓ*(2*(κ*ℓ)) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (MarginS50.price H.min hn hp hu' hδ)
    (Graph49.energy_nn (κ*ℓ) f)
  have h3 := (MarginS50.values H.min hn).1
  apply le_of_mul_le_mul_left _ h3
  linarith only [ht,h1,h2,mul_le_mul_of_nonneg_left he h3.le,
    mul_nonneg h3.le (Graph49.energy_nn (κ*ℓ) f)]

end ApplyS50
#print axioms ApplyS50.marked
