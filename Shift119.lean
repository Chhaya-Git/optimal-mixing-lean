module
public import Grid119

@[expose] public section

/-! On an even Fourier grid the half-turn is an exact permutation.
Writing it as a swap of the two halves avoids modular arithmetic. -/
noncomputable section
namespace PaperB.Overlap107
open Complex
set_option maxHeartbeats 1400000

private def turn119 (k : ℕ) (i : Fin (k+k)) : Fin (k+k) :=
  if h : i.val < k then ⟨i.val + k, by omega⟩ else ⟨i.val - k, by omega⟩

private theorem turn_inv119 (k : ℕ) : Function.Involutive (turn119 k) := by
  intro i
  apply Fin.ext
  by_cases h : i.val < k
  · have hu : ¬(turn119 k i).val < k := by
      rw [turn119,dite_eq_left h]
      exact not_lt_of_ge (Nat.le_add_left _ _)
    rw [turn119,dite_eq_right hu]
    change (turn119 k i).val - k = i.val
    rw [turn119,dite_eq_left h]
    exact Nat.add_sub_cancel _ _
  have hu : (turn119 k i).val < k := by
    rw [turn119,dite_eq_right h]
    change i.val - k < k
    omega
  rw [turn119,dite_eq_left hu]
  change (turn119 k i).val + k = i.val
  rw [turn119,dite_eq_right h]
  exact Nat.sub_add_cancel (le_of_not_gt h)

private theorem root_translate119 {k : ℕ} (hk : 0 < k) (i j : Fin (k+k))
    (h : j.val = i.val + k) : root119 (k+k) j = -root119 (k+k) i := by
  have h₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h₁ : ((k+k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add] at h₁
  unfold root119
  rw [h,Nat.cast_add,Nat.cast_add]
  have hz : 2 * (Real.pi:ℂ) * I * (i.val + k) / (k+k:ℂ) =
      2 * (Real.pi:ℂ) * I * i.val / (k+k:ℂ) + Real.pi * I := by
    field_simp
    ring
  rw [hz,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem half_shift119 {m : ℕ} (hm : 0 < m) (he : Even m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, root119 m (σ i) = -root119 m i := by
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := by omega
  refine ⟨⟨turn119 k,turn119 k,turn_inv119 k,turn_inv119 k⟩,fun i => ?_⟩
  change root119 (k+k) (turn119 k i) = -root119 (k+k) i
  by_cases h : i.val < k
  · exact root_translate119 hk i _ (by rw [turn119,dite_eq_left h])
  have h' : i.val = (turn119 k i).val + k := by
    rw [turn119,dite_eq_right h]
    exact (Nat.sub_add_cancel (le_of_not_gt h)).symm
  rw [root_translate119 hk _ i h',neg_neg]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.half_shift119
