module
public import RegularProjection109

@[expose] public section

/-! Uniform row, column and cell control for the tilted law at each
retained source, including the rate factor in column regularity. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

theorem Profile.normal109 (D : Profile x P) (H : Scale d q ℓ r)
    (a : Cell q) (ha : 0 < cell x a) (hs : a ∈ sources108 x P) :
    (∀ j ≠ a.1, |(q:ℝ)*lineRow (tilted x P a) j-1| ≤ 50*sourceTheta q) ∧
    (∀ k ≠ a.1, |(q:ℝ)*lineCol (tilted x P a) k-1| ≤ 50*sourceTheta q) ∧
    (∀ j ≠ a.1, ∀ k ≠ a.1, |(q:ℝ)*tilted x P a (j,k)-R x j k| ≤ 50*sourceTheta q) := by
  rcases a with ⟨i,i'⟩
  have he : i = i' := ((mem_sources108 _).mp hs).1
  subst i'
  let a := (i,i)
  let t := tilted x P a
  let w := ref x a
  have hd : 1-R x i i ≤ sourceTheta q := ((mem_sources108 _).mp hs).2.2.1
  have hw : Law w := ref_law D.bal a
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hh : hell t w ≤ 4*((sourceTheta q)^2/q) := D.hell109 a ha hs
  obtain ⟨hrow,hcol,hcell⟩ := project109 ht hw
  have hp := H.qp
  have hv := positive D.bal i i
  obtain ⟨hz,hz',hz''⟩ := available109 D.bal H i
  obtain ⟨hθ,hθ',_⟩ := H.source_bounds
  have hn (j k : Fin q) : 0 ≤ R x j k := mul_nonneg hp.le (D.bal.nn _ _)
  refine ⟨fun j hj => ?_,fun k hk => ?_,fun j hj k hk => ?_⟩
  · refine normal_scalar109 hp (sum_nonneg fun _ _ => ht.nn _) (w:=lineRow w j)
      (sum_nonneg fun _ _ => hw.nn _) hθ hθ' hz hz' hz'' le_rfl (hn j i)
      ((off109 D.bal i j hj).2.trans hd) ?_ ((hrow j).trans hh)
    rw [ref_row D.bal a j (mem_erase.mpr ⟨hj,mem_univ _⟩)]
    change (q:ℝ)*((1/q-x j i)/avail x i i)*avail x i i = _
    rw [mul_assoc,div_mul_cancel₀ _ hv.ne',mul_sub,mul_div_cancel₀ _ hp.ne']
    rfl
  · refine normal_scalar109 hp (sum_nonneg fun _ _ => ht.nn _) (w:=lineCol w k)
      (sum_nonneg fun _ _ => hw.nn _) hθ hθ' hz hz' hz'' le_rfl (hn i k)
      ((off109 D.bal i k hk).1.trans hd) ?_ ((hcol k).trans hh)
    rw [ref_col D.bal a k (mem_erase.mpr ⟨hk,mem_univ _⟩)]
    change (q:ℝ)*((1/q-x i k)/avail x i i)*avail x i i = _
    rw [mul_assoc,div_mul_cancel₀ _ hv.ne',mul_sub,mul_div_cancel₀ _ hp.ne']
    rfl
  · have hu : R x j k ≤ 1 := by
      have h := (single_le_sum (f:=x j) (fun y _ => D.bal.nn j y) (mem_univ k)).trans_eq
        (D.bal.row j)
      exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
    refine normal_scalar109 hp (ht.nn _) (hw.nn (j,k)) hθ hθ' hz hz' hz'' hu
      (le_refl 0) hθ.le ?_ ((hcell (j,k)).trans hh)
    have hc : compat a (j,k) := ⟨hj,hk⟩
    unfold w
    rw [ref,ite_eq_left hc,sub_zero]
    change (q:ℝ)*(x j k/avail x i i)*avail x i i = _
    rw [mul_assoc,div_mul_cancel₀ _ hv.ne']
    rfl

theorem Profile.regular109 (D : Profile x P) (H : Scale d q ℓ r)
    (a : Cell q) (ha : 0 < cell x a) (hs : a ∈ sources108 x P) :
    ColRegular (tilted x P a) a.1 r :=
  ⟨50*sourceTheta q,H.theta109.2.1,H.theta109.2.2,(D.normal109 H a ha hs).2.1⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.normal109
#print axioms PaperB.Overlap107.Profile.regular109
