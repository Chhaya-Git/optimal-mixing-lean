module
public import Eigen116
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-! Represent functions on ordered pairs by their extensions by zero
on the diagonal. Restrict the transition to the mean-zero subspace. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {d q : ℕ} {ℓ r θ : ℝ} {z : ℂ}

def offZero116 (q : ℕ) : Submodule ℂ (Fin q → Fin q → ℂ) where
  carrier := {f | (∀ i, f i i = 0) ∧ (∑ i, row116 f i) = 0}
  zero_mem' := by simp [row116]
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro i
      simp [hf,hg]
    · simp only [row116,Pi.add_apply,sum_add_distrib] at hf' hg' ⊢
      rw [hf',hg',zero_add]
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    constructor
    · intro i
      simp [hf]
    · simp only [row116,Pi.smul_apply,smul_eq_mul,←mul_sum] at hf' ⊢
      rw [hf',mul_zero]

def op116 (hq : 2 ≤ q) (θ : ℝ) : Module.End ℂ (offZero116 q) where
  toFun f := ⟨step116 θ f.1,fun i => by simp [step116],
    (step_total116 hq θ f.1).trans f.2.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext i j
    change step116 θ (f.1+g.1) i j = step116 θ f.1 i j + step116 θ g.1 i j
    by_cases h : i = j
    · simp [step116,h]
    simp only [step116,ite_eq_right h,Pi.add_apply,sum_add_distrib]
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext i j
    change step116 θ (c • f.1) i j = c * step116 θ f.1 i j
    by_cases h : i = j
    · simp [step116,h]
    simp only [step116,ite_eq_right h,Pi.smul_apply,smul_eq_mul,←mul_sum]
    ring

theorem spectrum_vector116 {hq : 2 ≤ q} (hs : z ∈ spectrum ℂ (op116 hq θ)) :
    ∃ f : Fin q → Fin q → ℂ, (∑ i, row116 f i) = 0 ∧
    (∃ i j, i ≠ j ∧ f i j ≠ 0) ∧ ∀ i j, i ≠ j → step116 θ f i j = z*f i j := by
  obtain ⟨f,hf,hne⟩ :=
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs).exists_hasEigenvector
  refine ⟨f.1,f.2.2,?_,?_⟩
  · by_contra! he
    apply hne
    apply Subtype.ext
    funext i j
    by_cases hij : i = j
    · subst j
      exact f.2.1 i
    exact he i j hij
  · intro i j _
    exact congrArg (fun g : offZero116 q => g.1 i j)
      (Module.End.mem_eigenspace_iff.mp hf)

theorem Scale.spectrum116 (H : Scale d q ℓ r) {hq : 2 ≤ q}
    (hs : z ∈ spectrum ℂ (op116 hq (theta116 d (q-1)))) :
    (d:ℝ)*(|theta116 d (q-1)|+‖z‖^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  obtain ⟨f,hz,hf,he⟩ := spectrum_vector116 hs
  exact H.eigen116 hz hf he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.op116
#print axioms PaperB.Overlap107.spectrum_vector116
#print axioms PaperB.Overlap107.Scale.spectrum116
