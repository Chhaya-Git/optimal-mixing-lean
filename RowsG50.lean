module
public import MomentG50

@[expose] public section

/-! The centred adjacency estimate pays both exceptional sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace RowsG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open MomentG50

def singleton (ℓ : ℝ) (s : LState G L) :=
  excess G (fun y => ind (single s y)) (exp ℓ/(2*ℓ^3))

def costly (B ℓ : ℝ) (s : LState G L) := excess G (price s) (exp ℓ*(B+1)/ℓ)

def good (B ℓ : ℝ) (s : LState G L) (v : V) :=
  ¬singleton ℓ s v ∧ ¬costly B ℓ s v

theorem count (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (s : LState G L) (hi : input B ℓ s) :
    mass (fun v => ¬good B ℓ s v) ≤ 2*((Fintype.card V:ℝ)/ℓ^18) := by
  let n := (Fintype.card V:ℝ)
  have hp := H.pos
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : mass (singleton ℓ s) ≤ n/ℓ^18 := by
    refine MomentG50.many H h hb _ (Copy50.indicator _) _ ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hi.2 (by positivity)) le_rfl) ?_
    change exp ℓ/n*(n/ℓ^4) + _ ≤ _
    field_simp
    linarith [H.min]
  have hc : mass (costly B ℓ s) ≤ n/ℓ^18 := by
    have hu : Copy50.unitTest (price s) := fun y =>
      ⟨(MomentG50.bounds s y).1.le,(MomentG50.bounds s y).2⟩
    refine MomentG50.many H h hb _ hu _ ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hi.1 (by positivity)) le_rfl) ?_
    change exp ℓ/n*(n*B/ℓ) + _ ≤ _
    field_simp
    linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 2 ≠ 0)]
  rw [two_mul]
  refine le_trans ?_ (add_le_add hs hc)
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : singleton ℓ s v <;> by_cases h2 : costly B ℓ s v <;> simp [good,h1,h2,ind]

end RowsG50
#print axioms RowsG50.count
