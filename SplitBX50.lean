module
public import CrossBW50
public import ExtremeBW50

@[expose] public section

/-! Five restrictions of a vector separate the bounded, large, overlap, sparse and extreme tests. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 NetBS50 SpikesBV50 BudgetBV50 TallBU50 SlotsBF50 EnsembleY50 RangeF50
namespace SplitBX50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

def light (ℓ : ℝ) (u : V → ℝ) (i : V) := if |u i| ≤ ℓ^24 then u i else 0

def high (ℓ : ℝ) (u : V → ℝ) (i : V) := if ℓ^6 ≤ |u i| then u i else 0

def low (ℓ : ℝ) (u : V → ℝ) (i : V) := if ℓ^6 ≤ |u i| then 0 else u i

def mid (ℓ : ℝ) (u : V → ℝ) := high ℓ (light ℓ u)

def spikes (ℓ : ℝ) (d : ℕ) (u : V → ℝ) (i : V) :=
  if |u i| ≤ ℓ^24 then 0 else if |u i| ≤ cap d ℓ then u i else 0

def giants (ℓ : ℝ) (d : ℕ) (u : V → ℝ) (i : V) :=
  if |u i| ≤ ℓ^24 then 0 else if |u i| ≤ cap d ℓ then 0 else u i

variable {u : V → ℝ}

omit [Fintype V] in
lemma low_entry (ℓ : ℝ) (u : V → ℝ) (x : V) : |low ℓ u x| ≤ ℓ^6 := by
  unfold low
  split
  · rw [abs_zero];positivity
  rename_i h
  exact (not_le.mp h).le

omit [Fintype V] in
lemma light_entry (ℓ : ℝ) (u : V → ℝ) (x : V) : |light ℓ u x| ≤ ℓ^24 := by
  unfold light
  split
  · assumption
  rw [abs_zero];positivity

omit [Fintype V] in
lemma middle_entry (ℓ : ℝ) (u : V → ℝ) (x : V) : |mid ℓ u x| ≤ ℓ^24 := by
  unfold mid high
  split
  · exact light_entry _ _ _
  rw [abs_zero];positivity

omit [Fintype V] in
lemma giant_entry (ℓ : ℝ) (d : ℕ) (u : V → ℝ) (x : V) :
    giants ℓ d u x ≠ 0 → cap d ℓ ≤ |giants ℓ d u x| := by
  unfold giants
  split_ifs <;>simp_all only [ne_eq,not_true_eq_false,false_implies]
  intro _
  exact (not_le.mp (by assumption)).le

lemma norm_light (ℓ : ℝ) (u : V → ℝ) : energy (light ℓ u) ≤ energy u := by
  refine sum_le_sum fun x _ => ?_
  unfold light;split <;>simp [sq_nonneg]

lemma norm_high (ℓ : ℝ) (u : V → ℝ) : energy (high ℓ u)+energy (low ℓ u) = energy u := by
  rw [energy,energy,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold low high;split <;>simp

lemma norm_giants (d : ℕ) (ℓ : ℝ) (u : V → ℝ) : energy (giants ℓ d u) ≤ energy u := by
  exact sum_le_sum fun x _ => by unfold giants;split_ifs <;>simp [sq_nonneg]

lemma tall (he : energy u ≤ 1024*Fintype.card V) (ℓ : ℝ) : Tall (high ℓ u) ℓ := by
  refine ⟨le_trans ?_ he,?_⟩
  · linarith only [norm_high ℓ u,PolarBS50.nonnegative (low ℓ u)]
  intro x
  unfold high
  split
  · exact fun _ => by assumption
  simp

lemma spike (hi : ∀ x, integral (u x)) (he : energy u ≤ 1024*Fintype.card V)
    (d : ℕ) (ℓ : ℝ) : Spike (spikes ℓ d u) d ℓ := by
  constructor
  · exact le_trans (sum_le_sum fun x _ => by unfold spikes;split_ifs <;>simp [sq_nonneg]) he
  · intro x
    unfold spikes
    split_ifs <;>simp_all only [ne_eq,not_true_eq_false,false_implies]
    intro _
    exact (not_le.mp (by assumption)).le
  · intro x
    unfold spikes
    split_ifs <;>first | assumption | rw [abs_zero];unfold cap;positivity
  intro x
  unfold spikes
  split_ifs <;>first | exact hi _ | exact NetBS50.zero

end SplitBX50
#print axioms SplitBX50.spike
