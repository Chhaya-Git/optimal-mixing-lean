module
public import Allowance50

@[expose] public section

/-! It suffices to bound the mass of large two-level predictions.
We need no tail bound for the original observed count as input. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Frame45 Stable50 Moves49 Rates49 Allowance50
namespace Empirical50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K u d κ δ : ℝ}

lemma finish {a W T M e : ℝ}
    (ha : 0 < a) (hm : 0 ≤ M) (he : e ≤ a/512)
    (h : 2 * a * (T - W) ≤ 4 * (a/512 + e) * M + a/16 * M)
    (hw : W ≤ 1/16 * M) : T ≤ 1/8 * M := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_right he hm,
    mul_le_mul_of_nonneg_left hw ha.le, mul_nonneg ha.le hm]

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include H hn

theorem ordinary (x : V)
    (h : mass (wide G L ℓ x) ≤ 1/16 * Fintype.card (LState G L)) :
    Stationary45.empirical G L ℓ := by
  obtain ⟨ha,he,_⟩ := margins H.min (Allowance50.wide H.min) hn
  have hm : 0 ≤ (Fintype.card (LState G L):ℝ) := Nat.cast_nonneg _
  apply finish ha hm he _ h
  exact (Compare50.ordinary (L:=L) H.deg (exp_pos _).le x ℓ).trans
    (le_add_of_nonneg_right (by positivity))

theorem weighted (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hs : Forms50.second (κ*ℓ) f ≤ δ * energy (κ*ℓ) f)
    (h : Compare50.weighted (κ*ℓ) ℓ f ≤ 1/16 * energy (κ*ℓ) f) :
    Graph49.empirical (κ*ℓ) ℓ f ≤ 1/8 * energy (κ*ℓ) f := by
  have hw := Allowance50.wide H.min
  obtain ⟨ha,he,_⟩ := margins H.min hw hn
  have hu := (Bound50.scale H hκ).1
  have hp : 0 ≤ κ*ℓ := by linarith only [hu]
  have hu' : κ*ℓ ≤ ℓ^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hk H.pos.le
  have hm := Graph49.energy_nn (κ*ℓ) f
  apply finish ha hm he _ h
  refine (Compare50.aggregate H.deg (exp_pos _).le hu ℓ f).trans (add_le_add le_rfl ?_)
  have hd := Coarse50.full H hκ f
  have h' : Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (δ+exp ℓ) * energy (κ*ℓ) f := by linarith only [hd,hs]
  exact (mul_le_mul_of_nonneg_left h' (show 0 ≤ 12*(κ*ℓ)*(1+exp ℓ)^2 by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (price H.min hw hn hp hu' hδ) hm)

end Empirical50
#print axioms Empirical50.ordinary
#print axioms Empirical50.weighted
