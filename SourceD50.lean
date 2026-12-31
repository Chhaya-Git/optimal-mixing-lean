module
public import GridGraph50

@[expose] public section

/-! The combined loss estimate at the source, in a form suitable
for the signed calculation before recording. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace SourceD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open BulkB50 Moves49
variable {κ δ W T : ℝ} {m N : ℕ}

theorem loss (D : Hyp G A L P R ℓ W T K)
    (h : GridD50.params ℓ b m N) (g : ApplyD50.grids G L ℓ b m N)
    (hp : cap (6*b+1) ≤ P)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hr : ∀ x i, regular G (mark G L x i) ℓ x)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f) :
    SourceB50.loss (κ*ℓ) R ℓ T f ≤
      ApplyD50.weighted (κ*ℓ) m f + 6/ℓ * Rates49.energy (κ*ℓ) f := by
  have hb : 0 < b := by simpa using (lt_div_iff₀ D.frame.pos).mp h.schedule.pos
  have hc : 2 * cap P ≤ ℓ := by
    have hpr := D.le
    refine le_trans ?_ D.upper
    unfold cap
    gcongr
  have h1 := SourceB50.joint D hban hr hκ hk f hδ hm
  have h2 := ApplyG50.loss D.frame D.induced D.spec D.size (by positivity : 0 ≤ 6*b)
    hp hc hban hκ hk f hδ hm
  have h3 := ApplyD50.loss D.frame D.size h g hban hκ hk f hδ hm
  have he : 6/ℓ = 3*(2/ℓ) := by ring
  rw [he]
  linarith only [h1,h2,h3]

end SourceD50
#print axioms SourceD50.loss
