module
public import SourceB50

@[expose] public section

/-! Control of the average reciprocal and of singleton incidence
is sufficient for the final one-level test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace MomentG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

def price (s : LState G L) (y : V) := 1 / ((act L s y).card:ℝ)

def single (s : LState G L) (y : V) := (act L s y).card ≤ 1

def input (B ℓ : ℝ) (s : LState G L) :=
  (∑ y, price s y) ≤ (Fintype.card V:ℝ) * B / ℓ ∧
    mass (single s) ≤ (Fintype.card V:ℝ)/ℓ^4

def excess (G : Network V) (p : V → ℝ) (b : ℝ) (v : V) :=
  b < ∑ y ∈ G.nb v, p y

lemma bounds (s : LState G L) (y : V) : 0 < price s y ∧ price s y ≤ 1 := by
  have hp := Rates49.size s y
  unfold price
  exact ⟨one_div_pos.mpr hp,(div_le_one hp).mpr
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hp))⟩

lemma many (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (p : V → ℝ) (hu : Copy50.unitTest p) (b : ℝ)
    (ha : exp ℓ / Fintype.card V * (∑ y, p y) + exp ℓ/(4*ℓ^3) ≤ b) :
    mass (excess G p b) ≤ (Fintype.card V:ℝ)/ℓ^18 := by
  let n := (Fintype.card V:ℝ)
  let c := exp ℓ/n * ∑ y, p y
  let D v := (∑ y ∈ A.nb v, p y) - c
  have hp := H.pos
  have h1 (v : V) : ind (excess G p b v) * (exp ℓ/(4*ℓ^3))^2 ≤ D v^2 := by
    by_cases he : excess G p b v
    · rw [ind_pos he,one_mul]
      have hh : b ≤ ∑ y ∈ A.nb v, p y := (le_of_lt he).trans
        (sum_le_sum_of_subset_of_nonneg (h.1 v) (fun y _ _ => (hu y).1))
      change c + _ ≤ _ at ha
      exact pow_le_pow_left₀ (by positivity) (by unfold D; linarith only [hh,ha]) _
    rw [ind_neg he,zero_mul]
    exact sq_nonneg _
  have h2 := (sum_le_sum (s:=univ) fun v _ => h1 v).trans (hb p)
  rw [← sum_mul] at h2
  have h3 : (∑ y, p y^2) ≤ n := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun y _ => ?_).trans_eq (by simp [n])
    rw [sq]
    exact (mul_le_of_le_one_right (hu y).1 (hu y).2).trans (hu y).2
  apply le_of_mul_le_mul_right _ (show 0 < (exp ℓ/(4*ℓ^3))^2 by positivity)
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  change 100*exp ℓ*n ≤ n/ℓ^18 * _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (MarginU50.power H.min (by decide : 24 ≤ 100)) hn,
    show 0 ≤ ℓ^24*n by positivity]

end MomentG50
#print axioms MomentG50.many
