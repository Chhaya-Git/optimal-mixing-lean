module
public import MarkCharge106

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB High105 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open PaperB.Redraw93
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K R P B b κ δ : ℝ} {m N : ℕ}


namespace High105
open GridD50 ApplyD50
variable {p : ℝ} {j : ℕ}
theorem initial106 (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (d : ∀ x i, InitialD50.fixed G (Moves49.mark G L x i) ℓ p j m x)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f) :
    weighted (κ*ℓ) m f ≤ 1/1024 * Rates49.energy (κ*ℓ) f := by
  have h := HighCharge106.marked H htop hn hκ hk f hδ hm (fun _ _ _ => True)
    (fun _ _ => start m)
    (fun x i => test105 (HighMoves106.frame H hban x i) (d x i))
  refine h.trans ?_
  have hz : ChargeG50.lost (κ*ℓ) f (fun _ _ _ => True) = 0 := by
    simp [ChargeG50.lost,part,ind]
  rw [hz,zero_add]
  exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ H.pos];linarith only [H.min])
    (Graph49.energy_nn _ _)

theorem empirical106 (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ)
    (h : Column50.Induced G A) (hb : Centred45.residual A (exp ℓ))
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hB : 0 ≤ B)
    (hM : 100*K*exp (4*(6*B+1)) ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ/Fintype.card C)))
    (D : params ℓ B m N) (g : grids G L ℓ B m N)
    (d : ∀ x i, InitialD50.fixed G (Moves49.mark G L x i) ℓ p j m x)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f) :
    ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 K ℓ) ≤ 1/256 * Rates49.energy (κ*ℓ) f :=
  HighApplyG106.marked H htop h hb hn (by positivity) hM hban hκ hk f hδ hm
    (HighApplyD106.marked H htop hn D g hban hκ hk f hδ hm
      (initial106 H htop hn d hban hκ hk f hδ hm))

end High105
#print axioms High105.initial106
#print axioms High105.empirical106
