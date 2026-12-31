module
public import Family105
public import Transfer105
public import Large105
public import Frame45

@[expose] public section

/-! Uniform pointwise bounds on the number of short lists. The threshold
is real, so a strict comparison with the integer cutoff handles both
equality at the threshold and a possible extra ban at a neighbour. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Independent44 Rare44
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {G A : Network V} {d q : ℕ}
    {L : V → Finset (Fin q)} {b : ℝ}

theorem short_bound105 (hq : above105 (Fintype.card V) d q)
    (hb : b ≤ (log (d:ℝ))^4) (s : LState A L)
    (h : mass (GridD50.short (cutoff105 d q) s) ≤ 1/(log d)^16 * Fintype.card V) :
    mass (Frame45.short L b s) ≤ (Fintype.card V:ℝ)/(log d)^16 := by
  have hp := hq.1.data.hℓ
  have hb' : 30/100*b < (cutoff105 d q:ℝ) := by
    have hm : (log (d:ℝ))^4*log d ≤ (cutoff105 d q:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_cutoff105 hq.1 hq.2 le_rfl))
    linarith only [hm,hb,mul_le_mul_of_nonneg_left hq.1.data.hl
      (show 0 ≤ (log (d:ℝ))^4 by positivity), pow_pos hp 4]
  refine le_trans (mass_mono ?_) (h.trans_eq (by ring))
  intro x hx
  exact Nat.cast_lt (α:=ℝ) |>.mp (lt_of_le_of_lt hx hb')

variable (hg : long105 d G) (hq : above105 (Fintype.card V) d q)
    (hb : b ≤ (log (d:ℝ))^4)
include hg hq hb

theorem ordinary_short105 (W : Finset V) (x : V) (i : G.State (Fin q))
    (Y : Finset V) (hY : Y ⊆ G.nb x \ W)
    (s : LState (Free45.cut G (W.erase x)) (Free45.lists G W x i Y)) :
    mass (Frame45.short (Free45.lists G W x i Y) b s) ≤ (Fintype.card V:ℝ)/(log d)^16 :=
  short_bound105 hq hb s (ordinary105 (hg q hq)
    (by rw [Fintype.card_fin]; exact cutoff105_le d q) W x i Y hY s)

theorem marked_short105 (U : Finset V) (σ : G.State (Fin q)) (x : V)
    (a : ↥(Pins50.lists G U σ x))
    (s : Moves49.Env (Pins50.free G U) (Pins50.lists G U σ) x a) :
    mass (Frame45.short (Moves49.mark (Pins50.free G U) (Pins50.lists G U σ) x a) b s) ≤
      (Fintype.card V:ℝ)/(log d)^16 :=
  short_bound105 hq hb s (marked105 (hg q hq)
    (by rw [Fintype.card_fin]; exact cutoff105_le d q) U σ x a s)

theorem free_short105 (U : Finset V) (σ : G.State (Fin q)) (s : Pins50.Space G U σ) :
    mass (Frame45.short (Pins50.lists G U σ) b s) ≤ (Fintype.card V:ℝ)/(log d)^16 :=
  short_bound105 hq hb s (free105 (hg q hq)
    (by rw [Fintype.card_fin]; exact cutoff105_le d q) U σ s)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.short_bound105
#print axioms PaperB.Redraw93.ordinary_short105
#print axioms PaperB.Redraw93.marked_short105
#print axioms PaperB.Redraw93.free_short105
