module
public import NetBS50

@[expose] public section

/-! Symmetry and polarization transfer a quadratic estimate to the squared row norm. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace PolarBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

def quadratic (G : Network V) (r B : ℝ) :=
  ∀ f : V → ℝ, |form G r f f| ≤ B * energy f

lemma nonnegative (a : V → ℝ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _

lemma comm (G : Network V) (r : ℝ) (a b : V → ℝ) : form G r a b = form G r b a := by
  rw [form,form,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RowBQ50.symmetric]
  ring

lemma left (G : Network V) (r x w : ℝ) (a b f : V → ℝ) :
    form G r (fun i => x*a i + w*b i) f = x*form G r a f + w*form G r b f := by
  simp only [form,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma right (G : Network V) (r x w : ℝ) (a b f : V → ℝ) :
    form G r f (fun i => x*a i + w*b i) = x*form G r f a + w*form G r f b := by
  rw [comm,left,comm _ _ a,comm _ _ b]

lemma expand (G : Network V) (r x w : ℝ) (a b : V → ℝ) :
    form G r (fun i => x*a i+w*b i) (fun i => x*a i+w*b i) =
      x^2*form G r a a + w^2*form G r b b + 2*x*w*form G r a b := by
  rw [left,right,right,comm G r b a]
  ring

lemma scale (x : ℝ) (a : V → ℝ) : energy (fun i => x*a i) = x^2*energy a := by
  simp only [energy,mul_pow,← mul_sum]

lemma polar (H : quadratic G r B) (a b : V → ℝ) :
    2*|form G r a b| ≤ B*(energy a + energy b) := by
  have h₁ := H (fun i => 1*a i + 1*b i)
  have h₂ := H (fun i => 1*a i + (-1)*b i)
  rw [expand] at h₁ h₂
  have h : energy (fun i => 1*a i + 1*b i) + energy (fun i => 1*a i + (-1)*b i) =
      2*(energy a + energy b) := by
    simp only [energy,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rcases le_or_gt 0 (form G r a b) with hu|hu
  · rw [abs_of_nonneg hu]
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,congrArg (B*·) h]
  rw [abs_of_neg hu]
  linarith only [(abs_le.mp h₂).2,(abs_le.mp h₁).1,congrArg (B*·) h]

lemma residual (H : quadratic G (d/(Fintype.card V:ℝ)) (10*√(d:ℝ))) (hd : 0 < d) :
    Centred45.residual G d := by
  intro f
  let r := d/(Fintype.card V:ℝ)
  let w (i : V) := (∑ j ∈ G.nb i, f j) - r*∑ j, f j
  let c := 10*√(d:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have he : form G r w (fun j => c*f j) = c * energy w := by
    rw [FormBO50.decompose,Star53.edges,energy]
    conv => rhs; rw [mul_sum]
    rw [show (∑ j, c*f j) = c*∑ j, f j by rw [mul_sum],mul_comm r, sum_mul,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,← mul_sum]
    unfold w
    ring
  have h := polar H w (fun j => c*f j)
  change 2*|form G r w _| ≤ c*_ at h
  rw [he,scale,abs_of_nonneg (mul_nonneg hc.le (nonnegative _))] at h
  change energy w ≤ 100*d*energy f
  rw [show 100*(d:ℝ)=c^2 by unfold c;rw [mul_pow,Real.sq_sqrt (by positivity)];ring]
  apply le_of_mul_le_mul_left _ hc
  linarith only [h]

end PolarBS50
#print axioms PolarBS50.residual
