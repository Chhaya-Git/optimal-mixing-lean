module
public import SplitBX50

@[expose] public section

/-! The exact decomposition of the quadratic form subtracts its overlap. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 NetBS50 SpikesBV50 BudgetBV50 TallBU50 SlotsBF50 EnsembleY50 RangeF50
namespace PartsBX50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open SplitBX50

variable {u : V → ℝ}

lemma polar (G : Network V) (r : ℝ) (f g : V → ℝ) :
    form G r (fun i => f i+g i) (fun i => f i+g i) =
      form G r f f + form G r g g + 2*form G r f g := by
  simpa only [one_mul,mul_one,one_pow] using PolarBS50.expand G r 1 1 f g

lemma add (G : Network V) (r : ℝ) (u f g : V → ℝ) :
    form G r u (fun i => f i+g i) = form G r u f + form G r u g := by
  simpa only [one_mul] using PolarBS50.right G r 1 1 f g u

variable (hl : 1 ≤ ℓ)
include hl

omit [Fintype V] in
lemma disjoint (u : V → ℝ) (d : ℕ) (x : V) :
    low ℓ u x ≠ 0 → spikes ℓ d u x=0 := by
  have hh := pow_le_pow_right₀ hl (by decide : 6 ≤ 24)
  unfold low spikes
  split
  · simp
  rename_i h
  rw [ite_eq_left ((not_le.mp h).le.trans hh)]
  exact fun _ => rfl

omit [Fintype V] in
lemma bounded (u : V → ℝ) :
    (fun x => low ℓ u x + mid ℓ u x) = light ℓ u := by
  funext x
  have hh := pow_le_pow_right₀ hl (by decide : 6 ≤ 24)
  unfold mid high low light
  by_cases h : |u x| ≤ ℓ^24
  · simp only [h,ite_true];split <;>simp
  have ht := hh.trans (not_le.mp h).le
  simp [h,ht]

omit [Fintype V] in
lemma upper (u : V → ℝ) (d : ℕ) :
    (fun x => mid ℓ u x + (spikes ℓ d u x + giants ℓ d u x)) = high ℓ u := by
  funext x
  have hh := pow_le_pow_right₀ hl (by decide : 6 ≤ 24)
  unfold spikes giants mid high light
  by_cases h : |u x| ≤ ℓ^24
  · simp [h]
  have ht := hh.trans (not_le.mp h).le
  simp [h,ht]
  split <;>simp

theorem identity (G : Network V) (r : ℝ) (u : V → ℝ) (d : ℕ) :
    form G r u u =
      form G r (light ℓ u) (light ℓ u) + form G r (high ℓ u) (high ℓ u) -
      form G r (mid ℓ u) (mid ℓ u) +
      2*form G r (low ℓ u) (spikes ℓ d u) + 2*form G r (low ℓ u) (giants ℓ d u) := by
  have hf := polar G r (low ℓ u) (high ℓ u)
  rw [show (fun i => low ℓ u i+high ℓ u i)=u by funext i;unfold low high;split <;>simp] at hf
  have hl' := polar G r (low ℓ u) (mid ℓ u)
  rw [bounded hl] at hl'
  have he := add G r (low ℓ u) (mid ℓ u) (fun i => spikes ℓ d u i+giants ℓ d u i)
  rw [upper hl,add] at he
  linarith only [hf,hl',he]

end PartsBX50
#print axioms PartsBX50.identity
