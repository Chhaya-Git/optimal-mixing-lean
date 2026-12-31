module
public import Test104
public import GrowMarkCharge101v103

@[expose] public section

/-! Fixed-scale exposure at every marked site controls the initial
weighted loss. No uniform list-length hypothesis is used here beyond
the frame and the fixed-scale exposure assumptions. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Independent44 Rare44 ObserveU50 SparseS50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ δ p : ℝ} {m k : ℕ}

theorem mark104 (H : WideFrame99.Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (d : FixedD50.all G L ℓ p m k)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f) :
    ApplyD50.weighted (κ*ℓ) k f ≤ 2/ℓ * Rates49.energy (κ*ℓ) f := by
  have h₁ := WideCharge101.marked H hn hκ hk f hδ hm (fun _ _ _ => True)
    (fun _ _ => GridD50.start k)
    (fun x i => test104 (WideMoves101.frame H hban x i) (d x i))
  rw [show ChargeG50.lost (κ*ℓ) f (fun _ _ _ => True) = 0 by simp [ChargeG50.lost,Redraw48.part,ind],
    zero_add] at h₁
  exact h₁

end PaperB.Redraw93
#print axioms PaperB.Redraw93.mark104
