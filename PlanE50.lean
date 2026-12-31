module
public import Fuse50Replay

@[expose] public section

/-! A proposed colouring of the original graph, a set of pins,
and one common additional ban at a subset of the mark's neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace PlanE50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

structure Plan (G : Network V) (C : Type*) where
  state : G.State C
  pins : Finset V
  mark : V
  extra : Finset V
  ban : C

namespace Plan
variable (d : Plan G C)

def names (v : V) :=
  if v ∈ d.extra then (G.legal v d.state).erase d.ban else G.legal v d.state

def brief (m : ℕ) (v : V) := v ∉ d.pins ∧ (d.names v).card < m

def frozen (m : ℕ) (v : V) := v ∈ d.pins ∨ v = d.mark ∨ (d.names v).card < m

def factor (m : ℕ) (i : C) (v : V) :=
  if d.frozen m v then ind (i ≠ d.state.val v)
  else 1 - if i ∈ d.names v then 1/((d.names v).card:ℝ) else 0

def score (m : ℕ) (v : V) :=
  ∑ i, ∏ y ∈ G.nb v, d.factor m i y

omit [Fintype V]

lemma names_iff : i ∈ d.names v ↔
    (∀ y ∈ G.nb v, i ≠ d.state.val y) ∧ (v ∈ d.extra → i ≠ d.ban) := by
  by_cases h : v ∈ d.extra <;> simp [names,h,G.allowed,and_comm]

lemma count (v : V) : (G.legal v d.state).card ≤ (d.names v).card + 1 := by
  unfold names
  split_ifs
  · by_cases he : d.ban ∈ G.legal v d.state
    · exact (card_erase_add_one he).symm.le
    rw [erase_eq_of_notMem he]
    omega
  omega

lemma probability (m : ℕ) (i : C) (v : V) : 0 ≤ d.factor m i v ∧ d.factor m i v ≤ 1 := by
  unfold factor
  split_ifs with h ha
  · exact Copy50.indicator (fun y => i ≠ d.state.val y) v
  · have hp : 1 ≤ ((d.names v).card:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i,ha⟩))
    have h0 : 0 < ((d.names v).card:ℝ) := by linarith
    exact ⟨sub_nonneg.mpr ((div_le_one h0).mpr hp),sub_le_self _ (by positivity)⟩
  simp

lemma fixed (hf : d.frozen m y) (hv : y ∈ G.nb v)
    (h : 0 < ∏ z ∈ G.nb v, d.factor m i z) : i ≠ d.state.val y := by
  intro e
  have he : d.factor m i y = 0 := by rw [factor,ite_eq_left hf,ind_neg (not_not.mpr e)]
  exact h.ne' (prod_eq_zero hv he)

end Plan
end PlanE50
#print axioms PlanE50.Plan.probability
#print axioms PlanE50.Plan.fixed
