module
public import PinnedE50

@[expose] public section

/-! Transfer a deterministic bound on the number of short lists from
the ambient graph to any prescription, with or without an extra ban.
The ambient test counts lists of size at most m, while the transferred
test counts lists of size strictly below m. This pays for the extra ban
without loss in the fraction, even after arbitrary squared weighting. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44 Redraw48
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {p : ℝ} {m : ℕ}

section
variable (h : BoundsE50.Poor G C p m) (hm : m ≤ Fintype.card C)
include h hm

theorem transfer105 {P S : Finset V} {x : V} {a : C}
    (r : TransferE50.realizes G L P x S a)
    (s : LState (Free45.cut G P) L) :
    mass (GridD50.short m s) ≤ p * Fintype.card V := by
  obtain ⟨σ,he⟩ := r s
  exact BoundsE50.short (G:=G) (L:=L) (m:=m) (p:=p)
    (d:=⟨σ,P,x,S,a⟩) (s:=s) he hm h

theorem ordinary105 (W : Finset V) (x : V) (i : G.State C)
    (Y : Finset V) (hY : Y ⊆ G.nb x \ W)
    (s : LState (Free45.cut G (W.erase x)) (Free45.lists G W x i Y)) :
    mass (GridD50.short m s) ≤ p * Fintype.card V :=
  transfer105 h hm (PinnedE50.ordinary G W x i Y hY) s

theorem marked105 (U : Finset V) (σ : G.State C) (x : V) (a : ↥(Pins50.lists G U σ x))
    (s : Moves49.Env (Pins50.free G U) (Pins50.lists G U σ) x a) :
    mass (GridD50.short m s) ≤ p * Fintype.card V :=
  transfer105 h hm (PinnedE50.marked G U x σ a) s

theorem free105 (U : Finset V) (σ : G.State C) (s : Pins50.Space G U σ) :
    mass (GridD50.short m s) ≤ p * Fintype.card V := by
  refine le_trans ?_ (h (Pins50.restore G U σ s))
  apply mass_mono
  intro v hv
  unfold GridD50.short Independent44.skip at hv
  by_cases hu : v ∈ U
  · rw [Pins50.allowed G U σ s v hu] at hv
    exact hv.le
  have he : act (Pins50.lists G U σ) s v = univ := by
    rw [Independent44.act,Pins50.lists,ite_eq_right hu]
    exact filter_true_of_mem fun _ _ _ hy => (hu ((Pins50.edge G U _ _).mp hy).1).elim
  rw [he,card_univ] at hv
  exact (not_lt.mpr hm hv).elim

end

/-- The weighted estimate applies to every function on the list states,
including the marked gradient fields. -/
theorem weighted105 (hs : ∀ s : LState G L, mass (GridD50.short m s) ≤ p * Fintype.card V)
    (F : LState G L → ℝ) :
    (∑ v, part F (fun s => GridD50.short m s v)) ≤ p * Fintype.card V * normSq F := by
  unfold part normSq
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (hs s) (sq_nonneg _)

theorem zero_tail105 (hs : ∀ s : LState G L, mass (GridD50.short m s) ≤ p * Fintype.card V)
    {r : ℝ} (hr : p * Fintype.card V ≤ r) (F : LState G L → ℝ) :
    part F (fun s => r < mass (GridD50.short m s)) = 0 := by
  refine sum_eq_zero fun s _ => ?_
  rw [ind_neg (not_lt.mpr ((hs s).trans hr)),mul_zero]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.transfer105
#print axioms PaperB.Redraw93.ordinary105
#print axioms PaperB.Redraw93.marked105
#print axioms PaperB.Redraw93.free105
#print axioms PaperB.Redraw93.weighted105
#print axioms PaperB.Redraw93.zero_tail105
