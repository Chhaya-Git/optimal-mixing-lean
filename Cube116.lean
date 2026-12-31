module
public import Transition116

@[expose] public section

/-! Closed walks of lengths one through three. The diagonal entries of
the cube have the same value at every admissible source. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

theorem two116 (θ : ℝ) (i j k l : Fin q) :
    (trans116 q θ ^ 2) (i,j) (k,l) =
      trans116 q θ (i,j) (j,k) * trans116 q θ (j,k) (k,l) := by
  rw [sq,Matrix.mul_apply,sum_eq_single_of_mem (j,k) (mem_univ _)]
  rintro ⟨a,b⟩ _ h
  by_cases ha : a = j
  · subst a
    have hb : k ≠ b := fun h' => h (by rw [h'])
    rw [broken116 _ _ _ hb,mul_zero]
  rw [broken116 _ _ _ ha,zero_mul]

theorem return116 (θ : ℝ) (h : i ≠ j) :
    (trans116 q θ ^ 2) (i,j) (i,j) = (base116 q θ+θ)^2 := by
  rw [two116,edge116 _ h h,edge116 _ h.symm h.symm]
  simp [jump116,sq]

theorem three_terms116 (θ : ℝ) (h : i ≠ j) :
    (trans116 q θ ^ 3) (i,j) (i,j) =
      ∑ _k ∈ (univ.erase j).erase i, (base116 q θ)^3 := by
  rw [pow_succ,Matrix.mul_apply,Fintype.sum_prod_type]
  have he : (univ.erase j).erase i = univ.filter (fun k => k ≠ i ∧ k ≠ j) := by
    ext k
    simp
  rw [he,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [two116]
    by_cases hi : k = i
    · subst k
      simp [diagonal116]
    by_cases hj : k = j
    · subst k
      simp [diagonal116]
    rw [edge116 _ h hj,edge116 _ (Ne.symm hj) (Ne.symm hi),edge116 _ hi h.symm,
      ite_eq_left ⟨hi,hj⟩]
    simp only [jump116,ite_eq_right hi,ite_eq_right h,ite_eq_right (Ne.symm hj),add_zero]
    ring
  intro l _ hl
  rw [broken116 _ _ _ hl.symm,mul_zero]

theorem three116 (θ : ℝ) (h : i ≠ j) :
    (trans116 q θ ^ 3) (i,j) (i,j) = ((q:ℝ)-2)*(base116 q θ)^3 := by
  have hq : 2 ≤ q := by omega
  rw [three_terms116 θ h,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ q-1),
    Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.two116
#print axioms PaperB.Overlap107.return116
#print axioms PaperB.Overlap107.three116
