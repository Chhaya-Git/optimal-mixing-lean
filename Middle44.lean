module
public import FlagsEntropy

@[expose] public section

/-! Finite algebraic version of the two-ball comparison of Paper B. -/
noncomputable section
open Finset
open scoped Classical
namespace PaperB.Middle

variable {V : Type*} [Fintype V]

def act (L : V → V → ℝ) (u : V → ℝ) (i : V) : ℝ := ∑ j, L i j * u j

lemma compare (L Z : V → V → ℝ)
    (zn : ∀ i j, 0 ≤ Z i j)
    (zr : ∀ i j, Z i j = (if i = j then 1 else 0) + ∑ a, Z i a * L a j)
    (u b : V → ℝ) (h : ∀ i, u i ≤ act L u i + b i) (x : V) :
    u x ≤ act Z b x := by
  have decomp : act Z u x = u x + act Z (act L u) x := by
    calc
      _ = ∑ j, ((if x = j then 1 else 0) + ∑ a, Z x a * L a j) * u j :=
        sum_congr rfl fun j _ => congrArg (· * u j) (zr x j)
      _ = _ := by
        simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, ↓reduceIte, sum_mul, mul_assoc]
        simp only [act, mul_sum]
        rw [sum_comm (s := univ) (t := univ) (f := fun j a => Z x a * (L a j * u j))]
  have bound : act Z u x ≤ act Z (act L u) x + act Z b x := by
    unfold act
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h i) (zn x i)
  linarith

def outside (A B : Finset V) (x : V) : Prop := x ∉ A ∧ x ∉ B

def lastEdge (L Z : V → V → ℝ) (A B : Finset V) (z i : V) : ℝ :=
  if outside A B i then ∑ j ∈ B, L i j * Z j z else 0

def firstEdge (L : V → V → ℝ) (A B : Finset V) (g : V → ℝ) (i : V) : ℝ :=
  if i ∈ A then ∑ j, if outside A B j then L i j * g j else 0 else 0

def remainder (Z : V → V → ℝ) (A B : Finset V) (z : V) (g : V → ℝ) (i : V) : ℝ :=
  if i ∈ A then Z i z else if i ∈ B then 0 else max (Z i z - g i) 0

/-- The first and last boundary steps are charged to their actual kernels.
On the exterior it suffices to have a supersolution. -/
theorem two_balls (L Z : V → V → ℝ) (A B : Finset V)
    (hAB : ∀ i ∈ A, i ∉ B) (sep : ∀ i ∈ A, ∀ j ∈ B, L i j = 0)
    (ln : ∀ i j, 0 ≤ L i j) (zn : ∀ i j, 0 ≤ Z i j)
    (zr : ∀ i j, Z i j = (if i = j then 1 else 0) + ∑ a, Z i a * L a j)
    (zl : ∀ i j, Z i j = (if i = j then 1 else 0) + ∑ a, L i a * Z a j)
    (x z : V) (hx : x ∈ A) (hz : z ∈ B) (g : V → ℝ)
    (super : ∀ i, outside A B i →
      (∑ j, if outside A B j then L i j * g j else 0) + lastEdge L Z A B z i ≤ g i) :
    Z x z ≤ act Z (firstEdge L A B g) x := by
  let u := remainder Z A B z g
  have un (j : V) : 0 ≤ u j := by
    unfold u remainder
    split
    · exact zn j z
    split
    · exact le_rfl
    exact le_max_right _ _
  have aux (i : V) (h : i ∉ B) : Z i z ≤ act L u i +
        ((∑ j, if outside A B j then L i j * g j else 0) + ∑ j ∈ B, L i j * Z j z) := by
    have hne : i ≠ z := fun e => h (e.symm ▸ hz)
    have base : Z i z = ∑ j, L i j * Z j z := by
      simpa only [hne, ↓reduceIte, zero_add] using zl i z
    rw [base, act, ← show (∑ j, if j ∈ B then L i j * Z j z else 0) =
        ∑ j ∈ B, L i j * Z j z by rw [← sum_filter, filter_mem_eq_inter, univ_inter],
        ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases ha : j ∈ A
    · simp [u, remainder, ha, outside, hAB j ha]
    by_cases hj : j ∈ B
    · simp [u, remainder, ha, hj, outside]
    simp only [outside, ha, hj, not_false_eq_true, and_self, ↓reduceIte, u, remainder, add_zero]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (Z j z - g j) 0]) (ln i j)
  have main (i : V) : u i ≤ act L u i + firstEdge L A B g i := by
    have pos : 0 ≤ act L u i := sum_nonneg fun j _ => mul_nonneg (ln i j) (un j)
    by_cases hi : i ∈ A
    · have ht : (∑ j ∈ B, L i j * Z j z) = 0 :=
        sum_eq_zero fun j hj => by rw [sep i hi j hj, zero_mul]
      have hs := aux i (hAB i hi)
      rw [ht, add_zero] at hs
      rw [show u i = Z i z by simp [u, remainder, hi], firstEdge, ite_eq_left hi]
      exact hs
    rw [firstEdge, ite_eq_right hi, add_zero]
    by_cases hb : i ∈ B
    · rw [show u i = 0 by simp [u,remainder,hi,hb]]
      exact pos
    change remainder Z A B z g i ≤ _
    rw [remainder, ite_eq_right hi, ite_eq_right hb, max_le_iff]
    refine ⟨?_, pos⟩
    have hs := super i ⟨hi,hb⟩
    rw [lastEdge, ite_eq_left (show outside A B i from ⟨hi,hb⟩)] at hs
    linarith [aux i hb]
  have h := compare L Z zn zr u _ main x
  rwa [show u x = Z x z by simp [u, remainder, hx]] at h

#print axioms two_balls
end PaperB.Middle

namespace PaperB.Middle

variable {V : Type*} [Fintype V]

lemma act_nn {L : V → V → ℝ} (h : ∀ i j, 0 ≤ L i j) {u : V → ℝ}
    (hu : ∀ j, 0 ≤ u j) (i : V) : 0 ≤ act L u i :=
  sum_nonneg fun j _ => mul_nonneg (h i j) (hu j)

/-- The ordinary Green kernel Y dominates the exterior solution even if the
two walks are completely different in the balls. -/
theorem ordinary (L Z M Y : V → V → ℝ) (A B : Finset V)
    (hAB : ∀ i ∈ A, i ∉ B) (sep : ∀ i ∈ A, ∀ j ∈ B, L i j = 0)
    (ln : ∀ i j, 0 ≤ L i j) (zn : ∀ i j, 0 ≤ Z i j)
    (mn : ∀ i j, 0 ≤ M i j) (yn : ∀ i j, 0 ≤ Y i j)
    (zr : ∀ i j, Z i j = (if i = j then 1 else 0) + ∑ a, Z i a * L a j)
    (zl : ∀ i j, Z i j = (if i = j then 1 else 0) + ∑ a, L i a * Z a j)
    (yl : ∀ i j, Y i j = (if i = j then 1 else 0) + ∑ a, M i a * Y a j)
    (agree : ∀ i j, outside A B i → outside A B j → L i j = M i j)
    (x z : V) (hx : x ∈ A) (hz : z ∈ B) :
    Z x z ≤ act Z (firstEdge L A B (act Y (lastEdge L Z A B z))) x := by
  let b := lastEdge L Z A B z
  have bn (i : V) : 0 ≤ b i := by
    unfold b lastEdge
    split
    · exact sum_nonneg fun j _ => mul_nonneg (ln i j) (zn j z)
    exact le_rfl
  refine two_balls L Z A B hAB sep ln zn zr zl x z hx hz _ ?_
  intro i hi
  have he : act Y b i = b i + act M (act Y b) i := by
    calc
      _ = ∑ j, ((if i = j then 1 else 0) + ∑ a, M i a * Y a j) * b j :=
        sum_congr rfl fun j _ => congrArg (· * b j) (yl i j)
      _ = _ := by
        simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, ↓reduceIte, sum_mul, mul_assoc]
        simp only [act, mul_sum]
        rw [sum_comm (s := univ) (t := univ) (f := fun j a => M i a * (Y a j * b j))]
  have ht : (∑ j, if outside A B j then L i j * act Y b j else 0) ≤ act M (act Y b) i := by
    refine sum_le_sum fun j _ => ?_
    by_cases h : outside A B j
    · rw [ite_eq_left h, agree i j hi h]
    rw [ite_eq_right h]
    exact mul_nonneg (mn i j) (act_nn yn bn j)
  exact (add_le_add_left ht _).trans_eq (by rw [add_comm]; exact he.symm)

#print axioms ordinary
end PaperB.Middle
