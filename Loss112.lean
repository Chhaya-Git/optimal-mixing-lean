module
public import Rare112
public import Avoid112

@[expose] public section

/-! After exposing the witness at the intersection, its row (or column)
must be absent from every other cell of the tail. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem loss_mass_row112 (t : Cell q → ℝ) (i j : Fin q) :
    (∑ b : Cell q, if b.1 = i ∧ b.2 ≠ j then t b else 0) = lineRow t i - t (i,j) := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · have he : univ.erase j = univ.filter fun k => k ≠ j := by ext; simp
    rw [lineRow,←sum_erase_eq_sub (mem_univ j),he,sum_filter]
    simp
  · intro k _ hki
    simp [hki]
  · simp

theorem loss_mass_col112 (t : Cell q → ℝ) (i j : Fin q) :
    (∑ b : Cell q, if b.2 = j ∧ b.1 ≠ i then t b else 0) = lineCol t j - t (i,j) := by
  rw [Fintype.sum_prod_type,sum_comm,sum_eq_single j]
  · have he : univ.erase i = univ.filter fun k => k ≠ i := by ext; simp
    rw [lineCol,←sum_erase_eq_sub (mem_univ i),he,sum_filter]
    simp
  · intro k _ hkj
    simp [hkj]
  · simp

theorem Scale.loss112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} {p : ℝ} (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) (F : Cell q → Prop)
    (hm : (∑ b, if F b then t b else 0) = p - t (i,j)) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧ ∀ k, ¬ F (z k)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J := by
  have hmass : (∑ b, if F b then t b else 0) ≤ 24/(q:ℝ) := by
    rw [hm]
    exact ((sub_le_self _ (ht.nn _)).trans (H.good_mass112 hg)).trans
      (div_le_div_of_nonneg_right (by norm_num) H.qp.le)
  have hcard : I.card + J.card ≤ (I.erase i).card + (J.erase j).card + 8 := by
    have h₀ (x : Fin q) (S : Finset (Fin q)) : S.card ≤ (S.erase x).card + 1 := by
      by_cases hx : x ∈ S
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    have h₁ := h₀ i I
    have h₂ := h₀ j J
    omega
  have he := H.arbitrary_forbidden112 (d:=d) ht (by omega) (by omega)
    hI hJ (erase_subset i I) (erase_subset j J) hcard F hmass
  rw [hm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (H.rare112 (by omega) le_rfl hp hg (ht.nn _) hx)
    (cov_nn111 ht _ _ _))

theorem Scale.loss_row112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} (hi : i ∈ I) (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧
      ∀ k, ¬ ((z k).1 = i ∧ (z k).2 ≠ j)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J :=
  H.loss112 ht hI hJ ((lineRow_law ht).nn i) (hI i hi) hx
    (fun b => b.1 = i ∧ b.2 ≠ j) (by
      refine Eq.trans ?_ (loss_mass_row112 t i j)
      refine sum_congr rfl fun b _ => ?_
      by_cases h : b.1 = i ∧ b.2 ≠ j <;> simp [h])

theorem Scale.loss_col112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} (hj : j ∈ J) (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧
      ∀ k, ¬ ((z k).2 = j ∧ (z k).1 ≠ i)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J :=
  H.loss112 ht hI hJ ((col_law111 ht).nn j) (hJ j hj) hx
    (fun b => b.2 = j ∧ b.1 ≠ i) (by
      refine Eq.trans ?_ (loss_mass_col112 t i j)
      refine sum_congr rfl fun b _ => ?_
      by_cases h : b.2 = j ∧ b.1 ≠ i <;> simp [h])

end PaperB.Overlap107
#print axioms PaperB.Overlap107.loss_mass_row112
#print axioms PaperB.Overlap107.loss_mass_col112
#print axioms PaperB.Overlap107.Scale.loss112
#print axioms PaperB.Overlap107.Scale.loss_row112
#print axioms PaperB.Overlap107.Scale.loss_col112
