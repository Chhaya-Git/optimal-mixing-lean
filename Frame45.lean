module
public import Size45
public import Fibre45
public import Geometry45
public import Boundary44

@[expose] public section

/-! Conditions on the lists, graph and palette for the local calculation. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Cutoff45 Forecast45 Shape45 Geometry45
namespace Frame45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K : ℝ} {g p x : V}

def B : ℝ := 10^8 * exp 400
def ratio (q ℓ : ℝ) : ℝ := exp ℓ / q
def adj (q ℓ : ℝ) (i : Fin 5) : ℝ :=
  ratio q ℓ * (1 + v i / (2 * ℓ * (1 - 100 / ℓ)))
def scale (q ℓ : ℝ) (i : Fin 5) : ℝ :=
  B * exp (-adj q ℓ i) * (1 + adj q ℓ i)

/-- Finite sufficient conditions. The graph need not be regular. -/
structure Frame (G : Network V) (L : V → Finset C) (ℓ K : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  large : 10^12 * B ≤ ℓ
  size : 10^10 * (3 * B * K)^2 ≤ ℓ
  hK : 1 ≤ K
  hq : 0 < Fintype.card C
  threshold : ratio (Fintype.card C) ℓ ≤ ℓ - 2 * log ℓ + log 2
  win : (Fintype.card C : ℝ) * exp (-ratio (Fintype.card C) ℓ) ≤ K * ℓ
  deg : ∀ y, ((G.nb y).card : ℝ) ≤ exp ℓ
  ball : ∀ y, (edges G y).card ≤ 2 * (insert y (Shape45.ball G y)).card
  bans : ∀ y, ((univ \ L y).card : ℝ) ≤ ℓ^2

variable (H : Frame G L ℓ K)
include H

lemma Frame.pos : 0 < ℓ := by linarith [H.min]

theorem Frame.window (i : Fin 5) : Window (Fintype.card C) ℓ K
    (ratio (Fintype.card C) ℓ) (adj (Fintype.card C) ℓ i) B (scale (Fintype.card C) ℓ i)
    (Size45.k ℓ) i := by
  have hq := H.hq
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [H.min] : (2:ℝ) ≤ ℓ)
  have h0 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  refine ⟨rfl, H.large, H.min, H.size, H.hK, rfl, ?_, H.threshold, ?_, H.win, rfl, rfl,
    Size45.upper H.min⟩
  · unfold ratio
    positivity
  · linarith [H.threshold]

def short (L : V → Finset C) (ℓ : ℝ) (s : LState G L) (g : V) : Prop :=
  ((act L s g).card : ℝ) ≤ 30 / 100 * ℓ

/-- At level one discard every short child and every unavailable direction. -/
theorem base (s : LState G L) (g p x : V)
    (not_many : ¬ Boundary44.lev G.nb (short L ℓ s) (2 * Size45.D ℓ) 1 g) :
    Pass L ℓ (S G g p x) s g 0 := by
  let A := (S G g p x).filter (fun y => ¬short L ℓ s y)
  have hAS : A ⊆ S G g p x := filter_subset _ _
  have hAg := hAS.trans (S_sub G g p x)
  apply Local45.initial (H.window 0) (S_indep G g p x) hAS hAg
  · exact (Nat.cast_le.mpr (card_le_card hAg)).trans (H.deg g)
  · intro y hy
    exact (not_le.mp (mem_filter.mp hy).2).le
  · have hn : ((G.nb g).filter (short L ℓ s)).card ≤ 2 * Size45.D ℓ := not_lt.mp not_many
    have hsub : G.nb g \ A ⊆ (G.nb g \ S G g p x) ∪ (G.nb g).filter (short L ℓ s) := by
      intro y hy
      obtain ⟨hyg, hyA⟩ := mem_sdiff.mp hy
      by_cases hs : short L ℓ s y
      · exact mem_union_right _ (mem_filter.mpr ⟨hyg, hs⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyg, fun hyS => hyA (mem_filter.mpr ⟨hyS,hs⟩)⟩)
    have hz : (G.nb g \ A).card ≤ 4 + 2 * Size45.D ℓ :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (cost_unicyclic G g p x (H.ball g)).2 hn))
    have hz' : ((G.nb g \ A).card : ℝ) ≤ 4 + 2 * (Size45.D ℓ : ℝ) := by exact_mod_cast hz
    linarith [H.bans g, Size45.cost H.min, Nat.cast_nonneg (α:=ℝ) (Size45.D ℓ)]

end Frame45
#print axioms Frame45.Frame.window
#print axioms Frame45.base
