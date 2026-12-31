module
public import MarkBound106

@[expose] public section

/-! Weighted grid and reciprocal transfers in the high-palette regime.
Adapted from GrowMarkCharge101v103. Use the same b for marking and
the cutoff in the empirical event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB High105 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open PaperB.Redraw93
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K R P B b κ δ : ℝ} {m N : ℕ}

namespace HighCharge106
open ChargeG50

theorem marked (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
    (J U : family G L)
    (ht : ∀ x i F, tau V ℓ * part F (fun s => ¬U x i s) ≤
      tau V ℓ * (part F (fun s => ¬J x i s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F) :
    lost (κ*ℓ) f U ≤ lost (κ*ℓ) f J + 2/ℓ * Rates49.energy (κ*ℓ) f := by
  have hu := (HighBound106.scale H htop hκ).1
  have hp : 0 ≤ κ*ℓ := by linarith only [hu]
  have hu' : κ*ℓ ≤ ℓ^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hk H.pos.le
  have ha := aggregate hu f J U ht
  have hd := HighCoarse106.full H htop hκ f
  have h' : Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (δ+exp ℓ) * Rates49.energy (κ*ℓ) f := by linarith only [hd,hm]
  have h1 := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ 4*exp ℓ*(2*(κ*ℓ)) by positivity)
  obtain ⟨h3,h4,_⟩ := MarginS50.values H.min hn
  have h5 := MarginB50.price H.min hn hp hu' hδ
  have h6 : 4 * exp ℓ * (2*(κ*ℓ) * (64 * (δ+exp ℓ))) ≤ tau V ℓ / ℓ := by
    have h7 := h5.trans (div_le_div_of_nonneg_right h4 H.pos.le)
    have h8 : 0 ≤ tau V ℓ / ℓ := div_nonneg (h3.le.trans h4) H.pos.le
    linarith only [h7,h8]
  have h2 := mul_le_mul_of_nonneg_right h6 (Graph49.energy_nn (κ*ℓ) f)
  apply le_of_mul_le_mul_left _ (h3.trans_le h4)
  rw [div_mul_eq_mul_div,mul_div_assoc] at h2
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [ha,h1,h2]

end HighCharge106

namespace HighApplyD106
open GridD50 ApplyD50
variable (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (D : params ℓ b m N)
include H htop hn D

variable (g : grids G L ℓ b m N)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include g hban hκ hk hδ hm

theorem loss :
    ApplyG50.weighted (κ*ℓ) (6*b) ℓ f ≤
      weighted (κ*ℓ) m f + 2/ℓ * Rates49.energy (κ*ℓ) f :=
  HighCharge106.marked H htop hn hκ hk f hδ hm (fun _ _ => start m)
    (fun _ _ => MomentG50.input (6*b) ℓ)
    (fun x i => step105 (HighMoves106.frame H hban x i) D (g x i))

theorem marked (he : weighted (κ*ℓ) m f ≤ 1/1024 * Rates49.energy (κ*ℓ) f) :
    ApplyG50.weighted (κ*ℓ) (6*b) ℓ f ≤ 1/512 * Rates49.energy (κ*ℓ) f := by
  refine (HighApplyD106.loss H htop hn D g hban hκ hk f hδ hm).trans ?_
  have h1 : 2/ℓ ≤ 1/1024 := by rw [div_le_iff₀ H.pos]; linarith [H.min]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)]

end HighApplyD106

namespace HighApplyG106
open MomentG50 ApplyG50
variable (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hB : 0 ≤ B) (hM : 100*K*exp (4*(B+1)) ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ/Fintype.card C)))
include H htop h hb hn hB hM

variable (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include hban hκ hk hδ hm

theorem loss :
    ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 K ℓ) ≤
      weighted (κ*ℓ) B ℓ f + 2/ℓ * Rates49.energy (κ*ℓ) f :=
  HighCharge106.marked H htop hn hκ hk f hδ hm (fun _ _ => input B ℓ)
    (fun _ _ => coarse105 K ℓ) (fun x i =>
      reciprocal_test105 (HighMoves106.frame H hban x i) h hb hn hB hM x)

theorem marked (he : weighted (κ*ℓ) B ℓ f ≤ 1/512 * Rates49.energy (κ*ℓ) f) :
    ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 K ℓ) ≤ 1/256 * Rates49.energy (κ*ℓ) f := by
  refine (HighApplyG106.loss H htop h hb hn hB hM hban hκ hk f hδ hm).trans ?_
  have h1 : 2/ℓ ≤ 1/512 := by rw [div_le_iff₀ H.pos]; linarith [H.min]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)]

end HighApplyG106

#print axioms HighCharge106.marked
#print axioms HighApplyD106.loss
#print axioms HighApplyD106.marked
#print axioms HighApplyG106.loss
#print axioms HighApplyG106.marked

