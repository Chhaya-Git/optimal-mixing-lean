module
public import BothPattern111

@[expose] public section

/-! The same conditional law for arbitrary missing sets. This includes
patterns with two missing rows or two missing columns. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

def blockMass111 (t : Cell q → ℝ) (A B : Finset (Fin q)) :=
  1-(∑ i ∈ A, lineRow t i)-(∑ j ∈ B, lineCol t j)+∑ i ∈ A, ∑ j ∈ B, t (i,j)

def blockLaw111 (t : Cell q → ℝ) (A B : Finset (Fin q)) (c : Cell q) :=
  if c.1 ∉ A ∧ c.2 ∉ B then t c/blockMass111 t A B else 0

theorem block_mass111 (ht : Law t) (A B : Finset (Fin q)) :
    (∑ c, if c.1 ∉ A ∧ c.2 ∉ B then t c else 0) = blockMass111 t A B := by
  have h₁ (i : Fin q) : (∑ j, if i ∉ A ∧ j ∉ B then t (i,j) else 0) =
      if i ∈ A then 0 else lineRow t i - ∑ j ∈ B, t (i,j) := by
    by_cases h : i ∈ A
    · simp [h]
    rw [ite_eq_right h, ←sum_compl_add_sum B]
    simp only [h,not_false_eq_true,true_and]
    have h₂ (j : Fin q) (hj : j ∈ Bᶜ) :
        (if j ∉ B then t (i,j) else 0) = t (i,j) := ite_eq_left (mem_compl.mp hj)
    rw [sum_congr rfl h₂,sum_eq_zero (s:=B) (fun j hj => ite_eq_right (not_not.mpr hj)),add_zero]
    exact eq_sub_of_add_eq (sum_compl_add_sum B _)
  have h₃ : ∑ i, (lineRow t i - ∑ j ∈ B, t (i,j)) = 1-∑ j ∈ B, lineCol t j := by
    rw [sum_sub_distrib,(lineRow_law ht).total,sum_comm]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [h₁]
  rw [← sum_compl_add_sum A]
  have h₄ (i : Fin q) (hi : i ∈ Aᶜ) :
      (if i ∈ A then 0 else lineRow t i - ∑ j ∈ B, t (i,j)) =
        lineRow t i - ∑ j ∈ B, t (i,j) := ite_eq_right (mem_compl.mp hi)
  rw [sum_congr rfl h₄,sum_eq_zero (s:=A) (fun i hi => ite_eq_left hi),add_zero]
  have h := sum_compl_add_sum A (fun i => lineRow t i - ∑ j ∈ B, t (i,j))
  rw [h₃,sum_sub_distrib (s:=A)] at h
  unfold blockMass111
  linarith only [h]

theorem block_mass_bounds111 (ht : Law t) (A B : Finset (Fin q)) :
    0 ≤ blockMass111 t A B ∧ blockMass111 t A B ≤ 1 := by
  rw [←block_mass111 ht]
  constructor
  · exact sum_nonneg fun i _ => ite_nonneg (ht.nn i) le_rfl
  refine (sum_le_sum (s:=univ) (g:=t) ?_).trans_eq ht.total
  intro i _
  split
  · exact le_rfl
  exact ht.nn _

theorem block_law111 (ht : Law t) (hz : 0 < blockMass111 t A B) :
    Law (blockLaw111 t A B) := by
  constructor
  · intro c
    exact ite_nonneg (div_nonneg (ht.nn c) hz.le) le_rfl
  have he (c : Cell q) : blockLaw111 t A B c =
      (if c.1 ∉ A ∧ c.2 ∉ B then t c else 0) / blockMass111 t A B := by
    unfold blockLaw111
    split <;> simp
  simp_rw [he]
  rw [←sum_div,block_mass111 ht,div_self hz.ne']

theorem block_cond111 (d : ℕ) (hA : A ⊆ I) (hB : B ⊆ J)
    (hz : 0 < blockMass111 t A B) :
    chance (d:=d) (pattern111 I J A B) t =
      blockMass111 t A B ^ d *
        chance (d:=d) (cover111 (I \ A) (J \ B)) (blockLaw111 t A B) := by
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : ∀ i, (z i).1 ∉ A ∧ (z i).2 ∉ B
  · have hs (i : Fin d) : blockLaw111 t A B (z i) = t (z i)/blockMass111 t A B :=
      ite_eq_left (h i)
    have he : pattern111 I J A B z ↔ cover111 (I \ A) (J \ B) z :=
      (pattern_target111 hA hB z).trans (and_iff_left h)
    simp only [wordWeight,he,hs,prod_div_distrib,
      prod_const,card_univ,Fintype.card_fin,mul_ite,mul_zero,
      mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hzero : ∏ i, blockLaw111 t A B (z i) = 0 :=
    prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp [wordWeight,pattern_target111 hA hB,h,hzero]

theorem block_singleton111 (t : Cell q → ℝ) (b : Cell q) :
    blockMass111 t {b.1} {b.2} = bothMass111 t b ∧
    blockLaw111 t {b.1} {b.2} = bothLaw111 t b := by
  have h : blockMass111 t {b.1} {b.2} = bothMass111 t b := by
    simp [blockMass111,bothMass111]
  refine ⟨h,?_⟩
  funext c
  by_cases he : compat b c
  · simp [blockLaw111,bothLaw111,h,he,he.1,he.2]
  have hn : ¬(c.1 ∉ ({b.1} : Finset _) ∧ c.2 ∉ ({b.2} : Finset _)) := by
    simpa [compat] using he
  rw [blockLaw111,bothLaw111,ite_eq_right hn,ite_eq_right he]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.block_mass111
#print axioms PaperB.Overlap107.block_mass_bounds111
#print axioms PaperB.Overlap107.block_law111
#print axioms PaperB.Overlap107.block_cond111
#print axioms PaperB.Overlap107.block_singleton111
