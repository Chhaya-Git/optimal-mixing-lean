module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 4 of Paper B. For a fixed active set and one common matrix of
pair weights, E denotes energy, Q the squared norm of the generator, and B
the weighted sum over pairs. The cutoff δ in this file stands for δ_* n
in the paper. Each prescription may have its own function space.

The normalised low-energy estimate and the crude lower bound are inputs.
We remove the cutoff separately on each fibre, then sum the resulting
inequalities. In particular we never infer a fibrewise cutoff from one
on the full space. The last theorem also derives the decompositions from a common partition.
Graph-specific estimates and operator identities remain inputs. -/

open Finset
namespace PaperB.Fibres

variable {c D δ : ℝ} {F : Type*} [SMul ℝ F]

/-- The only property of a quadratic form needed to normalise at energy one. -/
def Scales (A : F → ℝ) : Prop :=
  ∀ (t : ℝ) (f : F), A (t • f) = t ^ 2 * A f

/-- Rescale a positive-energy function before invoking the estimate at unit energy. -/
lemma normalise {E Q B : F → ℝ} (hE : Scales E) (hQ : Scales Q) (hB : Scales B)
    (low : ∀ g, E g = 1 → Q g ≤ δ → c ≤ B g)
    (f : F) (pos : 0 < E f) (cut : Q f ≤ δ * E f) :
    c * E f ≤ B f := by
  let t := Real.sqrt ((E f)⁻¹)
  have ht : t ^ 2 = (E f)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr pos.le)
  have e : E (t • f) = 1 := by
    rw [hE, ht, inv_mul_cancel₀ pos.ne']
  have q : Q (t • f) ≤ δ := by
    rw [hQ, ht, inv_mul_eq_div]
    exact (div_le_iff₀ pos).mpr cut
  have b := low (t • f) e q
  rw [hB, ht, inv_mul_eq_div] at b
  exact (le_div_iff₀ pos).mp b

/-- A single fibre. At zero energy the crude estimate alone suffices. -/
theorem penalised {E Q B : F → ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hd : 0 < δ)
    (hE : Scales E) (hQ : Scales Q) (hB : Scales B)
    (low : ∀ g, E g = 1 → Q g ≤ δ → c ≤ B g)
    (f : F) (en : 0 ≤ E f) (qn : 0 ≤ Q f) (crude : -(D * E f) ≤ B f) :
    c * E f ≤ B f + ((D + c) / δ) * Q f := by
  have hk := div_nonneg (add_nonneg hD hc) hd.le
  have hp := mul_nonneg hk qn
  rcases en.eq_or_lt with zero | pos
  · rw [← zero] at crude ⊢
    simpa using crude.trans (le_add_of_nonneg_right hp)
  by_cases cut : Q f ≤ δ * E f
  · exact (normalise hE hQ hB low f pos cut).trans (le_add_of_nonneg_right hp)
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge cut) hk
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne'] at h
    linarith only [h, crude]

variable {ι : Type*} [Fintype ι]

/-- Homogeneous bounds with the same penalty coefficient survive weighting.
The nonnegative fibre masses need not be normalised. -/
theorem average {p E Q B : ι → ℝ} {k : ℝ}
    (hp : ∀ i, 0 ≤ p i) (localBound : ∀ i, c * E i ≤ B i + k * Q i) :
    c * (∑ i, p i * E i) ≤ (∑ i, p i * B i) + k * (∑ i, p i * Q i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  calc
    _ = p i * (c * E i) := by ring
    _ ≤ p i * (B i + k * Q i) := mul_le_mul_of_nonneg_left (localBound i) (hp i)
    _ = _ := by ring

/-- Direct bridge to the penalised hypothesis of the entropy argument.
For a fixed global function, f i is its restriction to fibre i.
The last three equalities identify the given global quantities with the
averages computed using a common family of masses. -/
theorem bridge {G : ι → Type*} [∀ i, SMul ℝ (G i)]
    {E Q B : (i : ι) → G i → ℝ} {p : ι → ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hd : 0 < δ) (hp : ∀ i, 0 ≤ p i)
    (hE : ∀ i, Scales (E i)) (hQ : ∀ i, Scales (Q i)) (hB : ∀ i, Scales (B i))
    (low : ∀ i g, E i g = 1 → Q i g ≤ δ → c ≤ B i g)
    (f : (i : ι) → G i)
    (en : ∀ i, 0 ≤ E i (f i)) (qn : ∀ i, 0 ≤ Q i (f i))
    (crude : ∀ i, -(D * E i (f i)) ≤ B i (f i))
    {e q b : ℝ}
    (de : e = ∑ i, p i * E i (f i))
    (dq : q = ∑ i, p i * Q i (f i))
    (db : b = ∑ i, p i * B i (f i)) :
    c * e ≤ b + ((D + c) / δ) * q := by
  rw [de, dq, db]
  exact average (E := fun i => E i (f i)) (Q := fun i => Q i (f i))
    (B := fun i => B i (f i)) hp fun i =>
      penalised hc hD hd (hE i) (hQ i) (hB i) (low i) (f i) (en i) (qn i) (crude i)


section Partition

variable {Ω : Type*} [Fintype Ω]

noncomputable section
open scoped Classical

/-- The mass of a prescription, allowing infeasible prescriptions. -/
def fibreMass (pin : Ω → ι) (p : Ω → ℝ) (i : ι) : ℝ :=
  ∑ x, if pin x = i then p x else 0

/-- Conditional mean, defined as zero when the prescription has mass zero. -/
def fibreMean (pin : Ω → ι) (p : Ω → ℝ) (i : ι) (z : Ω → ℝ) : ℝ :=
  (∑ x, if pin x = i then p x * z x else 0) / fibreMass pin p i

omit [Fintype ι] in
lemma mass_nonneg (pin : Ω → ι) {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (i : ι) :
    0 ≤ fibreMass pin p i :=
  sum_nonneg fun x _ => by split <;> simp [hp]

/-- Total expectation for any real observable, including the signed pair form. -/
theorem disintegrate (pin : Ω → ι) {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (z : Ω → ℝ) :
    (∑ x, p x * z x) = ∑ i, fibreMass pin p i * fibreMean pin p i z := by
  calc
    _ = ∑ i, ∑ x, if pin x = i then p x * z x else 0 := by
      rw [sum_comm]
      simp
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      unfold fibreMean
      by_cases h : fibreMass pin p i = 0
      · rw [h, zero_mul]
        have hz := (sum_eq_zero_iff_of_nonneg
          (s := (univ : Finset Ω)) (f := fun x => if pin x = i then p x else 0)
          (fun x _ => by split <;> simp [hp])).mp h
        refine sum_eq_zero fun x hx => ?_
        by_cases hi : pin x = i
        · have hh : p x = 0 := by simpa [hi] using hz x hx
          simp [hh]
        · simp [hi]
      · rw [mul_div_cancel₀ _ h]

omit [Fintype ι] in
lemma mean_scales (pin : Ω → ι) (p : Ω → ℝ) (i : ι)
    {A : F → Ω → ℝ} (hom : ∀ (t : ℝ) f x, A (t • f) x = t ^ 2 * A f x) :
    Scales (fun f => fibreMean pin p i (A f)) := by
  intro t f
  unfold fibreMean
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (fun r => r / fibreMass pin p i) (sum_congr rfl fun x _ => ?_)
  by_cases hi : pin x = i
  · simp only [hi, ite_true, hom]
    ring
  · simp [hi]

/-- Derive the three disintegrations and their homogeneity from common
pointwise densities E, Q, B. In a graph application these have values
f(x) Af(x), (Af(x))² and the weighted pair sum at x. The caller must still
identify the local estimates for the prescribed graph with the conditional
means of these densities. No local hypotheses are needed at null fibres. -/
theorem partition (pin : Ω → ι) {p : Ω → ℝ}
    {E Q B : F → Ω → ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hd : 0 < δ) (hp : ∀ x, 0 ≤ p x)
    (hE : ∀ (t : ℝ) f x, E (t • f) x = t ^ 2 * E f x)
    (hQ : ∀ (t : ℝ) f x, Q (t • f) x = t ^ 2 * Q f x)
    (hB : ∀ (t : ℝ) f x, B (t • f) x = t ^ 2 * B f x)
    (low : ∀ i, 0 < fibreMass pin p i → ∀ g, fibreMean pin p i (E g) = 1 →
      fibreMean pin p i (Q g) ≤ δ → c ≤ fibreMean pin p i (B g))
    (f : F)
    (en : ∀ i, 0 < fibreMass pin p i → 0 ≤ fibreMean pin p i (E f))
    (qn : ∀ i, 0 < fibreMass pin p i → 0 ≤ fibreMean pin p i (Q f))
    (crude : ∀ i, 0 < fibreMass pin p i →
      -(D * fibreMean pin p i (E f)) ≤ fibreMean pin p i (B f)) :
    c * (∑ x, p x * E f x) ≤ (∑ x, p x * B f x) +
      ((D+c)/δ) * (∑ x, p x * Q f x) := by
  rw [disintegrate pin hp (E f), disintegrate pin hp (B f), disintegrate pin hp (Q f)]
  refine average (E := fun i => fibreMean pin p i (E f))
    (Q := fun i => fibreMean pin p i (Q f)) (B := fun i => fibreMean pin p i (B f))
    (mass_nonneg pin hp) ?_
  intro i
  rcases (mass_nonneg pin hp i).eq_or_lt with hi | hi
  · simp [fibreMean, ← hi]
  · exact penalised hc hD hd (mean_scales pin p i hE) (mean_scales pin p i hQ)
      (mean_scales pin p i hB) (low i hi) f (en i hi) (qn i hi) (crude i hi)

end
end Partition

#print axioms bridge
#print axioms partition

end PaperB.Fibres
