module
public import SwitchY50

@[expose] public section

/-! Assign unit total mass to all eligible moves from each
graph. A reverse move has at least the weight of the forward move
whenever the initial degree decreases strictly along the transfer. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace MovesY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 SwitchY50

abbrev Family (V : Type*) := Finset (Links V)
abbrev Move (V : Type*) := Links V × V

def moves (X : Family V) (a b : V) :=
  (X ×ˢ univ).filter fun e => e.2 ∈ eligible e.1 a b

def move (a b : V) (e : Move V) := (shift e.1 a b e.2,e.2)

def wt (a b : V) (e : Move V) := 1 / ((eligible e.1 a b).card:ℝ)

variable {D : Links V} {X : Family V} {e : Move V}

lemma mem : e ∈ moves X a b ↔ e.1 ∈ X ∧ e.2 ∈ eligible e.1 a b := by
  simp [moves]

lemma sum_weight (X : Family V) (a b : V) :
    ∑ e ∈ moves X a b, wt a b e =
      ∑ D ∈ X, ((eligible D a b).card:ℝ) * (1/((eligible D a b).card:ℝ)) := by
  rw [moves,sum_filter,sum_product]
  refine sum_congr rfl fun D _ => ?_
  simp only [wt,← sum_filter,sum_const,nsmul_eq_mul]
  simp

lemma weight (X : Family V) (a b : V) :
    ∑ e ∈ moves X a b, wt a b e ≤ X.card := by
  rw [sum_weight]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun D _ => ?_).trans_eq (by simp)
  by_cases h : ((eligible D a b).card:ℝ) = 0
  · simp [h]
  field_simp
  exact le_rfl

lemma full (h : ∀ D ∈ X, deg D b < deg D a) :
    ∑ e ∈ moves X a b, wt a b e = X.card := by
  rw [sum_weight]
  refine (sum_congr (g:=fun _ => (1:ℝ)) rfl fun D hD => ?_).trans (by simp)
  have ht : 0 < (eligible D a b).card := by
    have := h D hD
    have := gap D a b
    omega
  have hn : ((eligible D a b).card:ℝ) ≠ 0 := by positivity
  field_simp

variable (hy : y ∈ eligible D a b)
include hy

omit hy in
lemma unchanged (hv : v ≠ y) {z : V} (hz : z ≠ y) :
    v ∈ (graphOf (shift D a b y)).nb z ↔ v ∈ (graphOf D).nb z := by
  simp only [shift,edgeOf,mem_insert,mem_erase,ne_eq,same_key]
  grind

lemma number (h : deg D b < deg D a) :
    (eligible (shift D a b y) b a).card ≤ (eligible D a b).card := by
  obtain ⟨ha,hb,_,_⟩ := criteria.mp hy
  have hs : eligible (shift D a b y) b a ⊆ insert y (eligible D b a) := by
    intro v hv
    by_cases he : v = y
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert_of_mem ?_
    simpa only [eligible,mem_erase,mem_sdiff,unchanged (D:=D) (a:=a) (b:=b) he ha,unchanged (D:=D) (a:=a) (b:=b) he hb] using hv
  have ht := (card_le_card hs).trans (card_insert_le _ _)
  have hg := gap D a b
  omega

end MovesY50
#print axioms MovesY50.full
#print axioms MovesY50.number
