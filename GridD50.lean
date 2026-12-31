module
public import PriceD50

@[expose] public section

/-! The grid hypothesis is deterministic and concerns only short
centres. There are no assumptions on the empirical law after a redraw. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open MomentG50
open Draw44 (expect)
namespace GridD50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B b : ℝ}

open DeviationD50
variable {m N : ℕ}

def short (m : ℕ) (s : LState G L) (v : V) := Independent44.skip L m s v

def start (m : ℕ) (s : LState G L) :=
  mass (short m s) ≤ (Fintype.card V:ℝ)/200

def low (m : ℕ) (x : V) (u : ℝ) (s : LState G L) (v : V) :=
  short m s v ∧ forecast m x v s < 2/u

structure params (ℓ b : ℝ) (m N : ℕ) : Prop where
  schedule : ScalesD50.schedule ℓ (b/ℓ) N
  top : 1 ≤ (m:ℝ) * (b/ℓ)
  bottom : 320 * log ℓ ≤ 2 / (ScalesD50.price (b/ℓ) N)

def grid (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (m N : ℕ) (x : V) :=
  ∀ s : LState G L, start m s → ∀ j ≤ N,
    mass (low m x (ScalesD50.price (b/ℓ) j) s) ≤ (Fintype.card V:ℝ)/(ScalesD50.r j)^10

lemma point (D : params ℓ b m N) (x : V) (s : LState G L) (v : V)
    (j : ℕ) (hj : j ≤ N) :
    ind (ScalesD50.price (b/ℓ) j < MomentG50.price s v) ≤
      ind (low m x (ScalesD50.price (b/ℓ) j) s v) + ind (anomaly ℓ m x v s) := by
  let u := ScalesD50.price (b/ℓ) j
  have hp := D.schedule.pos
  have hu : b/ℓ ≤ u := le_mul_of_one_le_left hp.le (ScalesD50.one j)
  have h0 : 0 < u := hp.trans_le hu
  have hn : u ≤ ScalesD50.price (b/ℓ) N := mul_le_mul_of_nonneg_right
    (ScalesD50.mono hj) hp.le
  by_cases he : u < MomentG50.price s v
  · rw [ind_pos he]
    have ha : ((act L s v).card:ℝ)*u < 1 := by
      rw [MomentG50.price,lt_div_iff₀ (Rates49.size s v),mul_comm] at he
      exact he
    have hs : short m s v := by
      have h1 := D.top.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (ha.trans_le h1) h0.le)
    by_cases h : forecast m x v s < 2/u
    · rw [ind_pos (show low m x u s v from ⟨hs,h⟩)]
      exact le_add_of_nonneg_right (ind_nonneg _)
    have hh := le_of_not_gt h
    have hz : anomaly ℓ m x v s := by
      refine ⟨D.bottom.trans ((div_le_div_of_nonneg_left (by norm_num) h0 hn).trans hh),?_⟩
      have h2 : ((act L s v).card:ℝ) < 1/u := (lt_div_iff₀ h0).mpr ha
      linarith only [hh,h2,show 2/u = 2*(1/u) by ring]
    rw [ind_pos hz]
    exact le_add_of_nonneg_left (ind_nonneg _)
  rw [ind_neg he]
  exact add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem levels (D : params ℓ b m N) (g : grid G L ℓ b m N x)
    (s : LState G L) (h : start m s)
    (he : (∑ v, ind (anomaly ℓ m x v s)) ≤ tau V ℓ/2) :
    PriceD50.limits (MomentG50.price s) ℓ (b/ℓ) N := by
  intro j hj
  have ht := sum_le_sum (s:=univ) fun v _ => point D x s v j hj
  rw [sum_add_distrib] at ht
  exact ht.trans (add_le_add (g s h j hj) he)

end GridD50
#print axioms GridD50.point
#print axioms GridD50.levels
