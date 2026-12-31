module
public import StepD50

@[expose] public section

/-! The only empirical input left by the grid is a small constant
fraction of lists below the initial threshold. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace ApplyD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open GridD50
variable {m N : ℕ} {κ δ : ℝ}

def ordinary (G : Network V) (L : V → Finset C) (m : ℕ) :=
  mass (fun s : LState G L => ¬start m s) ≤ 1/1024 * Fintype.card (LState G L)

def weighted (u : ℝ) (m : ℕ) (f : LState G L → ℝ) :=
  ChargeG50.lost u f (fun _ _ => start m)

def grids (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (m N : ℕ) :=
  ∀ x i, grid G (Moves49.mark G L x i) ℓ b m N x

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (D : params ℓ b m N)
include H hn D

theorem unmarked (g : grid G L ℓ b m N x) (he : ordinary G L m) :
    ApplyG50.ordinary G L (6*b) ℓ := by
  have hp := ChargeG50.unmarked H.min hn x _ _ (StepD50.test H D g)
  have h2 : (Fintype.card (LState G L):ℝ)/ℓ ≤ 1/1024 * Fintype.card (LState G L) := by
    rw [div_le_iff₀ H.pos]
    linarith only [mul_le_mul_of_nonneg_right (show 1024 ≤ ℓ by linarith [H.min])
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]
  unfold ordinary at he
  unfold ApplyG50.ordinary
  linarith only [he,hp,h2]

variable (g : grids G L ℓ b m N)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include g hban hκ hk hδ hm

theorem loss :
    ApplyG50.weighted (κ*ℓ) (6*b) ℓ f ≤
      weighted (κ*ℓ) m f + 2/ℓ * Rates49.energy (κ*ℓ) f :=
  ChargeG50.marked H hn hκ hk f hδ hm (fun _ _ => start m)
    (fun _ _ => MomentG50.input (6*b) ℓ)
    (fun x i => StepD50.test (Moves49.frame H hban x i) D (g x i))

theorem marked (he : weighted (κ*ℓ) m f ≤ 1/1024 * Rates49.energy (κ*ℓ) f) :
    ApplyG50.weighted (κ*ℓ) (6*b) ℓ f ≤ 1/512 * Rates49.energy (κ*ℓ) f := by
  refine (loss H hn D g hban hκ hk f hδ hm).trans ?_
  have h1 : 2/ℓ ≤ 1/1024 := by rw [div_le_iff₀ H.pos]; linarith [H.min]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)]

end ApplyD50
#print axioms ApplyD50.unmarked
#print axioms ApplyD50.loss
#print axioms ApplyD50.marked
