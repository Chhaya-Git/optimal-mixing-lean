module
public import Shrink45
public import Margin45
public import Volume45
public import Pins45
public import Inherit45

@[expose] public section

/-! Ordinary one-site bound from an empirical tail and a graph estimate. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Frame45 Centre45 Spectral45
namespace Stationary45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ}

/-- More than 2n/(log d)^10 vertices have at most 0.30 log d available names. -/
def many (G : Network V) (L : V → Finset C) (ℓ : ℝ) (t : LState G L) : Prop :=
  2 * (Fintype.card V : ℝ) / ℓ^10 < ((univ.filter (Frame45.short L ℓ t)).card : ℝ)

def empirical (G : Network V) (L : V → Finset C) (ℓ : ℝ) : Prop :=
  Rare44.mass (many G L ℓ) ≤ 1/8 * Fintype.card (LState G L)

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include H hn hb he

theorem safe (s : LState G L)
    (hs : ((univ.filter (Frame45.short L ℓ s)).card : ℝ) ≤
      2 * (Fintype.card V : ℝ) / ℓ^10 + (1 + exp ℓ)^3) : Resolve45.Test G L ℓ s := by
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  obtain ⟨big,b₁,b₂⟩ := Margin45.margins H.min hn
  have ht := Shrink45.shrink G (Frame45.short L ℓ s) (exp ℓ) (Size45.D ℓ) hd hD big
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans b₁) he
  apply Spectral45.contract G (Boundary44.inT G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4)
    (exp ℓ) (Size45.D ℓ) hd hD big _ hb
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by
    linarith only [(mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 500 * exp ℓ)).trans b₂])

theorem rows (x : V) (hem : empirical G L ℓ) : Nonempty (Rows H x) := by
  refine Resolve45.rows H x (many G L ℓ) hem ?_ ?_
  · intro t ht
    exact safe H hn hb he t ((le_of_not_gt ht).trans (le_add_of_nonneg_right (by positivity)))
  · intro z a s t hp ht
    exact safe H hn hb he s ((Volume45.prior H x z a s t hp).trans
      (add_le_add_left (le_of_not_gt ht) _))

theorem short (x : V) (hem : empirical G L ℓ) :
    4 * Rare44.mass (fun s : LState G L => Frame45.short L ℓ s x) ≤
      Fintype.card (LState G L) := by
  obtain ⟨M⟩ := rows H hn hb he x hem
  exact Centre45.quarter H x M

omit H in
theorem pinned (F : Frame G (fun _ => (univ : Finset C)) ℓ K)
    {h : ℕ} (hh : (h:ℝ) ≤ ℓ^2) (W : Finset V) (x : V)
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h (W.erase x))
    (i : G.State C) (S : Finset V) (hS : S ⊆ G.nb x \ W)
    (hem : empirical (Free45.cut G (W.erase x)) (Free45.lists G W x i S) ℓ)
    (y : V) (hy : y ∉ W) :
    4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
  have F' := Inherit45.frame F hc hh i S
  have sub : ∀ z, (Free45.cut G (W.erase x)).nb z ⊆ G.nb z :=
    fun _ _ hz => ((Free45.mem_cut G).mp hz).2.2
  obtain ⟨M⟩ := rows F' hn (bilinear_mono sub hb) (expansion_mono sub he) y hem
  exact Pins45.count W x i S hS y hy F' M

end Stationary45
#print axioms Stationary45.short
#print axioms Stationary45.pinned
