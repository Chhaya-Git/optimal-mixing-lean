module
public import Mix111

@[expose] public section

/-! Every word with positive endpoint mass stays in the support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {a b : Cell q} {t : Cell q → ℝ} {u : ℝ}

theorem col_law111 (ht : Law t) : Law (lineCol t) := by
  refine ⟨fun j => sum_nonneg fun _ _ => ht.nn _,?_⟩
  have h := ht.total
  rw [Fintype.sum_prod_type] at h
  unfold lineCol
  rw [sum_comm]
  exact h

theorem row_mix111 (ht : Law t) (u : ℝ) : lineRow (mix111 t u) = lineRow t := by
  funext i
  have hb : (∑ j, product111 t (i,j)) = lineRow t i := by
    simp only [product111]
    rw [←mul_sum,(col_law111 ht).total,mul_one]
  change (∑ j, mix111 t u (i,j)) = _
  simp only [mix111,change111,sum_add_distrib,←mul_sum,sum_sub_distrib,hb]
  simp [lineRow]

theorem col_mix111 (ht : Law t) (u : ℝ) : lineCol (mix111 t u) = lineCol t := by
  funext j
  have hb : (∑ i, product111 t (i,j)) = lineCol t j := by
    simp only [product111]
    rw [←sum_mul,(lineRow_law ht).total,one_mul]
  change (∑ i, mix111 t u (i,j)) = _
  simp only [mix111,change111,sum_add_distrib,←mul_sum,sum_sub_distrib,hb]
  simp [lineCol]

theorem mix_eq111 (t : Cell q → ℝ) (u : ℝ) (b : Cell q) :
    mix111 t u b = (1-u) * product111 t b + u * t b := by
  unfold mix111 change111
  ring

theorem mix_law111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Law (mix111 t u) := by
  constructor
  · intro c
    rw [mix_eq111]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2)
      (mul_nonneg ((lineRow_law ht).nn _) ((col_law111 ht).nn _))) (mul_nonneg hu.1 (ht.nn _))
  rw [Fintype.sum_prod_type]
  change (∑ i, lineRow (mix111 t u) i) = 1
  rw [row_mix111 ht,(lineRow_law ht).total]

theorem mix_support111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 < t b) : 0 < mix111 t u b := by
  have hr : 0 < lineRow t b.1 :=
    hb.trans_le (single_le_sum (f:=fun j => t (b.1,j)) (fun j _ => ht.nn _) (mem_univ b.2))
  have hc : 0 < lineCol t b.2 :=
    hb.trans_le (single_le_sum (f:=fun i => t (i,b.2)) (fun i _ => ht.nn _) (mem_univ b.1))
  have hp : 0 < product111 t b := mul_pos hr hc
  rw [mix_eq111]
  rcases hu.2.eq_or_lt with h|h
  · simpa [h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hp) (mul_nonneg hu.1 hb.le)

theorem Profile.path_pos111 (D : Profile x P) (ha : 0 < cell x a)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < chance (d:=d) (valid a) (mix111 (tilted x P a) u) := by
  have hv := freq_law (D.law a ha) D.len
  have hs := D.positive_ref ha
  have ht : Law (tilted x P a) := tilt_law hv hs
  exact (word_entropy D.len (D.law a ha) (D.support a ha) (mix_law111 ht hu)
    (fun b hb => mix_support111 ht hu (tilt_pos hv hs b hb))).1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_mix111
#print axioms PaperB.Overlap107.col_mix111
#print axioms PaperB.Overlap107.Profile.path_pos111

