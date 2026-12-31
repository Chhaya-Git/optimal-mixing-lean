module
public import Relative37
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Finite sign averaging, the simultaneous error calculation and
the colour selector argument in §11. There is no bound on the number
of colours in the sign identity. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperB.Relative

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

def sgn (σ : I → Bool) (i : I) : ℝ := if σ i then 1 else -1

/-- Reversing just the i-th sign preserves the counting measure. -/
def flip (i : I) : (I → Bool) ≃ (I → Bool) :=
  let f := fun σ : I → Bool => fun j => if j = i then !(σ j) else σ j
  have twice : Function.Involutive f := by
    intro σ
    funext j
    by_cases h : j = i <;> simp [f,h]
  ⟨f, f, twice, twice⟩

lemma vanish (i j : I) (h : i ≠ j) (z : I → ℝ) :
    ∑ σ, (sgn σ i * z i) * (sgn σ j * z j) = 0 := by
  let g := fun σ => (sgn σ i * z i) * (sgn σ j * z j)
  suffices (∑ σ, g σ) = ∑ σ, -g σ by
    rw [Finset.sum_neg_distrib] at this
    change (∑ σ, g σ) = 0
    linarith
  refine Fintype.sum_equiv (flip i) g (fun σ => -g σ) ?_
  intro σ
  have flip_apply (k : I) : flip i σ k = if k = i then !(σ k) else σ k := rfl
  cases hs : σ i <;> cases ht : σ j <;> simp [g, sgn, flip_apply, h.symm, hs, ht]

lemma signed_sq (z : I → ℝ) :
    (∑ σ, (∑ i, sgn σ i * z i)^2) =
      (Fintype.card (I → Bool) : ℝ) * (∑ i, z i ^ 2) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have k (σ : I → Bool) : sgn σ i * z i * (sgn σ i * z i) = z i * z i := by
      cases hs : σ i <;> simp [sgn, hs]
    simp [k]
  · exact fun j _ h => vanish j i h z
  · simp

lemma signed_bound (σ : I → Bool) (z : I → ℝ) (hz : ∑ i, |z i| ≤ 1) :
    |∑ i, sgn σ i * z i| ≤ 1 := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans _ hz)
  apply sum_le_sum
  intro i _
  cases hs : σ i <;> simp [sgn,hs]

/-- Any common bound for scalar signed tests also works for the whole vector.
The measure need not be normalised, and the weights can include F squared. -/
theorem vector (w : Ω → ℝ) (r : Ω → I → ℝ) {B : ℝ}
    (hs : ∀ σ, (∑ x, w x * (∑ i, sgn σ i * r x i)^2) ≤ B) :
    (∑ x, w x * (∑ i, r x i ^ 2)) ≤ B := by
  have hp : (0:ℝ) < Fintype.card (I → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  have h := sum_le_sum (s := univ) (fun σ _ => hs σ)
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum, signed_sq, Finset.sum_const, card_univ, nsmul_eq_mul] at h
  rw [Finset.mul_sum]
  convert h using 1
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- For each centre a single colour can incur a variance cost.
Aggregating the scalar bounds thus counts the total variance once. -/
theorem selector {J : Type*} [Fintype J] (w : Ω → ℝ) (r : Ω → I → ℝ)
    (a : J → ℝ) (colour : J → I) {C e : ℝ}
    (h : ∀ i, (∑ x, w x * r x i ^ 2) ≤
      C * (e + ∑ j, if colour j = i then a j else 0)) :
    (∑ x, w x * ∑ i, r x i ^ 2) ≤ C * (Fintype.card I * e + ∑ j, a j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := univ) (t := univ)]
  simp

/-- A second moment for all coordinates bounds the probability of
any bad coordinate. No union bound over the palette is needed. -/
theorem simultaneous (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (r : Ω → I → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∑ x, if ∃ i, t ≤ |r x i| then w x else 0) ≤
      (∑ x, w x * ∑ i, r x i ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity : 0 < t^2), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    apply mul_le_mul_of_nonneg_left _ (hw x)
    refine le_trans ?_ (single_le_sum (f := fun j => r x j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))
    simpa using pow_le_pow_left₀ ht.le hi 2
  · rw [zero_mul]
    exact mul_nonneg (hw x) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- A finite version of the last step of §12. Let u,v,z be the
observed fraction, its first prediction and its second prediction.
The total bad mass is controlled by the masses of the two exceptional
events and the relative second moment already bounded in §11. -/
theorem transfer (w u v z : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hz : ∀ x, 0 ≤ z x) {t : ℝ} (ht : 0 < t) :
    (∑ x, if t ≤ u x then w x else 0) ≤
      (∑ x, if t/2 < |u x - v x| then w x else 0) +
      (∑ x, if t/4 < z x then w x else 0) +
      12/t * ∑ x, w x * ((v x-z x)^2 / (v x+z x)) := by
  rw [← sum_add_distrib, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hw' := hw x
  have hv' := hv x
  have hz' := hz x
  have nn : 0 ≤ 12/t * (w x * ((v x-z x)^2 / (v x+z x))) := by positivity
  by_cases h₁ : t/2 < |u x - v x|
  · split_ifs <;> linarith
  by_cases h₂ : t/4 < z x
  · split_ifs <;> linarith
  rw [ite_eq_right h₁, ite_eq_right h₂, zero_add, zero_add]
  split
  · rename_i hu
    have h : t/2 ≤ v x := by linarith [(abs_le.mp (le_of_not_gt h₁)).2]
    have hdiff : t/4 ≤ v x - z x := by linarith
    have hsum : v x + z x ≤ 3 * (v x-z x) := by linarith
    have mass : t/12 ≤ (v x-z x)^2 / (v x+z x) := by
      rw [le_div_iff₀ (by linarith : 0 < v x + z x)]
      nlinarith [mul_le_mul_of_nonneg_left hsum ht.le,
        mul_le_mul_of_nonneg_right hdiff (by linarith : 0 ≤ v x-z x)]
    refine le_trans (b := 12/t * (w x * (t/12))) ?_ ?_
    · exact le_of_eq (by field_simp)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass hw') (by positivity)
  · exact nn

#print axioms vector
#print axioms selector
#print axioms simultaneous
#print axioms transfer
end PaperB.Relative
