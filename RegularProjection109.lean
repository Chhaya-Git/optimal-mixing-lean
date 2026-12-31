module
public import RegularScale109
public import LineRef107

@[expose] public section

/-! A discrepancy estimate for a retained source applies separately to
every row, column and cell. The off-diagonal entries touching the source
are charged directly to its missing mass. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

theorem project109 {t w : Cell q → ℝ} (ht : Law t) (hw : Law w) :
    (∀ j, (√(lineRow t j)-√(lineRow w j))^2 ≤ hell t w) ∧
    (∀ j, (√(lineCol t j)-√(lineCol w j))^2 ≤ hell t w) ∧
    (∀ a, (√(t a)-√(w a))^2 ≤ hell t w) := by
  refine ⟨fun j => ?_,fun j => ?_,fun a => ?_⟩
  · have h := hell_project (f:=fun i => t (j,i)) (g:=fun i => w (j,i))
      (fun i => ht.nn _) (fun i => hw.nn _)
    unfold hell
    rw [Fintype.sum_prod_type]
    exact h.trans (single_le_sum (f:=fun i => ∑ k, (√(t (i,k))-√(w (i,k)))^2)
      (fun i _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  · have h := hell_project (f:=fun i => t (i,j)) (g:=fun i => w (i,j))
      (fun i => ht.nn _) (fun i => hw.nn _)
    unfold hell
    rw [Fintype.sum_prod_type,sum_comm]
    exact h.trans (single_le_sum (f:=fun i => ∑ k, (√(t (k,i))-√(w (k,i)))^2)
      (fun i _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  · exact single_le_sum (f:=fun b => (√(t b)-√(w b))^2) (fun _ _ => sq_nonneg _) (mem_univ a)

theorem off109 (B : Balanced x) (i j : Fin q) (hj : j ≠ i) :
    R x i j ≤ 1-R x i i ∧ R x j i ≤ 1-R x i i := by
  have hp : 0 < (q:ℝ) := by linarith only [size B]
  have h₁ : ∑ k, R x i k = 1 := by
    unfold R
    rw [←mul_sum,B.row,mul_div_cancel₀ _ hp.ne']
  have h₂ : ∑ k, R x k i = 1 := by
    unfold R
    rw [←mul_sum,B.col,mul_div_cancel₀ _ hp.ne']
  have h := mem_erase.mpr ⟨hj,mem_univ j⟩
  have hn (a b : Fin q) : 0 ≤ R x a b := mul_nonneg hp.le (B.nn a b)
  constructor
  · rw [←h₁,←sum_erase_eq_sub (mem_univ i)]
    exact single_le_sum (fun k _ => hn i k) h
  · rw [←h₂,←sum_erase_eq_sub (mem_univ i)]
    exact single_le_sum (fun k _ => hn k i) h

theorem available109 (B : Balanced x) (H : Scale d q ℓ r) (i : Fin q) :
    1/2 ≤ avail x i i ∧ avail x i i ≤ 1 ∧ 1-avail x i i ≤ 2*sourceTheta q := by
  have hp := H.qp
  have hsmall : 2/(q:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith only [H.many]
  have hdiag : x i i ≤ 1/(q:ℝ) :=
    (single_le_sum (f:=x i) (fun k _ => B.nn i k) (mem_univ i)).trans_eq (B.row i)
  rw [allowed B]
  rw [show 2/(q:ℝ) = 2*(1/q) by ring] at hsmall ⊢
  exact ⟨by linarith only [hsmall,B.nn i i],by linarith only [hdiag,B.nn i i],
    by linarith only [B.nn i i,H.theta109.1]⟩

theorem Profile.hell109 (D : Profile x P) (a : Cell q) (ha : 0 < cell x a)
    (hs : a ∈ sources108 x P) :
    hell (tilted x P a) (ref x a) ≤ 4*((sourceTheta q)^2/q) :=
  (tilt_hell (freq_law (D.law a ha) D.len) (ref_law D.bal a) (D.positive_ref ha)).trans
    (mul_le_mul_of_nonneg_left ((mem_sources108 a).mp hs).2.2.2 (by norm_num))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.project109
#print axioms PaperB.Overlap107.off109
#print axioms PaperB.Overlap107.available109
#print axioms PaperB.Overlap107.Profile.hell109
