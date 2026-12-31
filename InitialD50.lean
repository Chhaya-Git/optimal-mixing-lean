module
public import SourceD50

@[expose] public section

/-! A fixed-scale exposure bound supplies the initial input to
the grid whenever a uniform positive fraction of long lists is known. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace InitialD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open GridD50 DeviationD50
variable {m k : ℕ}

def scarce (m : ℕ) (p : ℝ) (s : LState G L) :=
  mass (GridD50.short m s) ≤ p*Fintype.card V

def exception (m k : ℕ) (x : V) (s : LState G L) (v : V) :=
  GridD50.short m s v ∧ forecast m x v s < 2*(k:ℝ)

structure fixed (G : Network V) (L : V → Finset C) (ℓ p : ℝ) (m k : ℕ) (x : V) : Prop where
  margin : p < 1
  order : k ≤ m
  lower : 320 * log ℓ ≤ 2*(k:ℝ)
  fraction : ∀ s : LState G L, scarce m p s
  exposure : ∀ s : LState G L, scarce m p s →
    mass (exception m k x s) ≤ (Fintype.card V:ℝ)/500

variable {p : ℝ} (H : Frame G L ℓ K) (d : fixed G L ℓ p m k x)

include d in
lemma point (s : LState G L) (v : V) :
    ind (GridD50.short k s v) ≤ ind (exception m k x s v) + ind (anomaly ℓ m x v s) := by
  by_cases hs : GridD50.short k s v
  · rw [ind_pos hs]
    by_cases he : forecast m x v s < 2*(k:ℝ)
    · have ht : GridD50.short m s v := lt_of_lt_of_le hs d.order
      rw [ind_pos (show exception m k x s v from ⟨ht,he⟩)]
      exact le_add_of_nonneg_right (ind_nonneg _)
    have hk : ((act L s v).card:ℝ) < k := Nat.cast_lt.mpr hs
    have ha : anomaly ℓ m x v s := ⟨d.lower.trans (le_of_not_gt he),by linarith⟩
    rw [ind_pos ha]
    exact le_add_of_nonneg_left (ind_nonneg _)
  rw [ind_neg hs]
  exact add_nonneg (ind_nonneg _) (ind_nonneg _)

include H d in
theorem test (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬start k s) ≤
      tau V ℓ * (part F (fun _ => ¬True) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F := by
  refine TestG50.test H x m (anomaly ℓ m x) (fun _ => True) _ (probability H.pos m x) ?_ F
  intro s _ he
  have ht := sum_le_sum (s:=univ) fun v _ => point d s v
  rw [sum_add_distrib] at ht
  have hu := d.exposure s (d.fraction s)
  have hp : tau V ℓ ≤ (Fintype.card V:ℝ)/500 := div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) (by norm_num)
    (by linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 16 ≠ 0)])
  unfold start mass at he
  unfold mass at hu
  linarith only [ht,hu,hp,le_of_not_ge he,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

end InitialD50
#print axioms InitialD50.test
