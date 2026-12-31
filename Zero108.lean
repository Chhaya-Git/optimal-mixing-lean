module
public import Cost107
public import TiltCompare107

@[expose] public section

/-! Equality in the two nonnegative error terms forces a uniform overlap
and the uniform compatible neighbour distribution at every source. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1200000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem dev_zero108 (H : Balanced x) (hz : dev x = 0) :
    ∀ i j, x i j = 1/(q:ℝ)^2 := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  intro i j
  unfold dev at hz
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp
    hz i (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ _)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  apply mul_left_cancel₀ hp.ne'
  rw [he]
  field_simp

theorem hell_zero108 {A : Type*} [Fintype A] {v w : A → ℝ}
    (hv : Law v) (hw : Law w) (hh : hell v w = 0) : v = w := by
  funext a
  unfold hell at hh
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh a (mem_univ _)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  rw [←sq_sqrt (hv.nn a),he,sq_sqrt (hw.nn a)]

theorem Profile.zero108 (D : Profile x P) (hz : dev x = 0) (hh : hbar x P = 0) :
    (∀ i j, x i j = 1/(q:ℝ)^2) ∧ (∀ a, freq (P a) = ref x a) := by
  have hx := dev_zero108 D.bal hz
  have hp : 0 < (q:ℝ) := by linarith only [size D.bal]
  refine ⟨hx,fun a => ?_⟩
  have ha : 0 < cell x a := by rw [cell,hx]; positivity
  unfold hbar at hh
  have hs := (sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_nonneg ((cell_law D.bal).nn b) (hell_nonneg _ _))).mp hh a (mem_univ _)
  exact hell_zero108 (freq_law (D.law a ha) D.len) (ref_law D.bal a)
    ((mul_eq_zero.mp hs).resolve_left ha.ne')

theorem uniform_ref108 (H : Balanced x) (hx : ∀ i j, x i j = 1/(q:ℝ)^2)
    {a b : Cell q} (hc : compat a b) : ref x a b = 1/((q:ℝ)-1)^2 := by
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have hp : 0 < (q:ℝ)-1 := by linarith only [size H]
  rw [ref,ite_eq_left hc,div_eq_iff (positive H _ _).ne',cell,allowed H,hx,hx]
  field_simp
  ring

theorem Profile.zero_freq108 (D : Profile x P) (hz : dev x = 0) (hh : hbar x P = 0)
    (a b : Cell q) : freq (P a) b = if compat a b then 1/((q:ℝ)-1)^2 else 0 := by
  obtain ⟨hx,hf⟩ := D.zero108 hz hh
  rw [hf a]
  by_cases hc : compat a b
  · rw [ite_eq_left hc,uniform_ref108 D.bal hx hc]
  · simp only [ref,ite_eq_right hc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.dev_zero108
#print axioms PaperB.Overlap107.hell_zero108
#print axioms PaperB.Overlap107.Profile.zero108
#print axioms PaperB.Overlap107.uniform_ref108
#print axioms PaperB.Overlap107.Profile.zero_freq108
