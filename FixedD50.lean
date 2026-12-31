module
public import InitialD50

@[expose] public section

/-! The fixed-scale test removes both empirical hypotheses. The
initial positive fraction and exposure estimates concern the graph only. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace FixedD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open InitialD50
variable {κ δ p W T : ℝ} {m k N : ℕ}

def all (G : Network V) (L : V → Finset C) (ℓ p : ℝ) (m k : ℕ) :=
  ∀ x i, fixed G (Moves49.mark G L x i) ℓ p m k x

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include H hn

theorem unmarked (d : fixed G L ℓ p m k x) : ApplyD50.ordinary G L k := by
  have hp := ChargeG50.unmarked H.min hn x _ _ (InitialD50.test H d)
  rw [show mass (fun _ : LState G L => ¬True) = 0 by simp [mass,ind],zero_add] at hp
  refine hp.trans ?_
  rw [div_le_iff₀ H.pos]
  linarith only [mul_le_mul_of_nonneg_right (show 1024 ≤ ℓ by linarith [H.min])
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]

variable (d : all G L ℓ p m k)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
include d hban hκ hk hδ hm

theorem loss : ApplyD50.weighted (κ*ℓ) k f ≤ 2/ℓ * Rates49.energy (κ*ℓ) f := by
  have h1 := ChargeG50.marked H hn hκ hk f hδ hm (fun _ _ _ => True)
    (fun _ _ => GridD50.start k)
    (fun x i => InitialD50.test (Moves49.frame H hban x i) (d x i))
  rw [show ChargeG50.lost (κ*ℓ) f (fun _ _ _ => True) = 0 by simp [ChargeG50.lost,part,ind],
    zero_add] at h1
  exact h1

theorem marked :
    ApplyD50.weighted (κ*ℓ) k f ≤ 1/1024 * Rates49.energy (κ*ℓ) f := by
  refine (loss H hn d hban hκ hk f hδ hm).trans ?_
  have h1 : 2/ℓ ≤ 1/1024 := by rw [div_le_iff₀ H.pos]; linarith [H.min]
  exact mul_le_mul_of_nonneg_right h1 (Graph49.energy_nn (κ*ℓ) f)

omit H hn in
theorem source (D : BulkB50.Hyp G A L P R ℓ W T K)
    (h : GridD50.params ℓ b k N) (g : ApplyD50.grids G L ℓ b k N)
    (hp : cap (6*b+1) ≤ P) (hr : ∀ x i, BulkB50.regular G (Moves49.mark G L x i) ℓ x) :
    SourceB50.loss (κ*ℓ) R ℓ T f ≤ 8/ℓ * Rates49.energy (κ*ℓ) f := by
  refine (SourceD50.loss D h g hp hban hr hκ hk f hδ hm).trans ?_
  exact (add_le_add (loss D.frame D.size d hban hκ hk f hδ hm) le_rfl).trans_eq (by ring)

end FixedD50
#print axioms FixedD50.unmarked
#print axioms FixedD50.marked
#print axioms FixedD50.source
