module
public import Rows108
public import Height108

@[expose] public section

/-! The sources used for the column estimate. A uniform charge handles
both ways a matched diagonal entry can be discarded. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

def sourceTheta (q : ℕ) := (q:ℝ)^(-(1/48):ℝ)

def sourceRows (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  (J x).filter fun i =>
    1-R x i i ≤ sourceTheta q ∧ hsrc x P (i,i) ≤ (sourceTheta q)^2/q

def sources108 (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  (sourceRows x P).image (fun i => (i,i))

theorem mem_sources108 (a : Cell q) :
    a ∈ sources108 x P ↔ a.1 = a.2 ∧ a.1 ∈ J x ∧
      1-R x a.1 a.1 ≤ sourceTheta q ∧ hsrc x P a ≤ (sourceTheta q)^2/q := by
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ⟨rfl,mem_filter.mp hi⟩
  · rcases a with ⟨i,j⟩
    rintro ⟨(h : i = j),hi⟩
    subst j
    exact mem_image.mpr ⟨i,mem_filter.mpr hi,rfl⟩

theorem Scale.source_bounds (H : Scale d q ℓ r) :
    0 < sourceTheta q ∧ sourceTheta q ≤ 1 ∧
      20100*(q:ℝ)^(9/10:ℝ) ≤ (sourceTheta q)^2*q := by
  have hp := H.qp
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  unfold sourceTheta
  refine ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hq (by norm_num),?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) hp.ne',log_pow,log_rpow hp,log_rpow hp]
  push_cast
  linarith only [H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20100)]

theorem source_charge (B : Balanced x) (H : Scale d q ℓ r)
    {i : Fin q} (hi : i ∈ J x) :
    (sourceTheta q)^2 * (1 - (if i ∈ sourceRows x P then (q:ℝ)*cell x (i,i) else 0)) ≤
      (1-R x i i) + (q:ℝ)^2 * (cell x (i,i)*hsrc x P (i,i)) := by
  have hp := H.qp
  obtain ⟨ht,ht',_⟩ := H.source_bounds
  have ht₂ : (sourceTheta q)^2 ≤ sourceTheta q := by
    rw [sq]; exact mul_le_of_le_one_left ht.le ht'
  have hR : R x i i = (q:ℝ)*cell x (i,i) := rfl
  have hc := (cell_law B).nn (i,i)
  have hn : 0 ≤ hsrc x P (i,i) := hell_nonneg _ _
  have he : 0 ≤ (q:ℝ)^2 * (cell x (i,i)*hsrc x P (i,i)) := by positivity
  split
  · rw [←hR]
    exact (mul_le_of_le_one_left (diag108 B i) (ht₂.trans ht')).trans
      (le_add_of_nonneg_right he)
  · rename_i h
    rw [sub_zero,mul_one]
    by_cases hδ : 1-R x i i ≤ sourceTheta q
    · have hh : (sourceTheta q)^2/q < hsrc x P (i,i) :=
        lt_of_not_ge fun h' => h (mem_filter.mpr ⟨hi,hδ,h'⟩)
      have hm := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp hh).le
        (mul_nonneg hp.le hc)
      have hd := mul_le_of_le_one_left (diag108 B i) (ht₂.trans ht')
      rw [hR] at hd ⊢
      linarith only [hm,hd]
    exact (ht₂.trans (le_of_not_ge hδ)).trans (le_add_of_nonneg_right he)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mem_sources108
#print axioms PaperB.Overlap107.Scale.source_bounds
#print axioms PaperB.Overlap107.source_charge
