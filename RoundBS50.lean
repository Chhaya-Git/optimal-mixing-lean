module
public import PolarBS50

@[expose] public section

/-! Rounding towards zero and recovering an arbitrary homogeneous quadratic estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace RoundBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open PolarBS50 NetBS50

lemma round (x : ℝ) : ∃ a : ℝ, integral a ∧ a^2 ≤ x^2 ∧ (x-a)^2 ≤ 1 := by
  let b := (⌊|x|⌋₊:ℝ)
  have h : b ≤ |x| := Nat.floor_le (abs_nonneg _)
  have h₁ : |x| < b+1 := Nat.lt_floor_add_one _
  have h₂ : (|x|-b)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have he : b^2 ≤ x^2 := (pow_le_pow_left₀ hb h _).trans_eq (sq_abs _)
  rcases le_or_gt 0 x with hx|hx
  · exact ⟨b,⟨_,abs_of_nonneg hb⟩,he,abs_of_nonneg hx ▸ h₂⟩
  refine ⟨-b,⟨_,by rw [abs_neg,abs_of_nonneg hb]⟩,by simpa only [neg_sq] using he,?_⟩
  rw [abs_of_neg hx] at h₂
  linarith only [h₂]

def test (G : Network V) (d : ℕ) :=
  ∀ a : V → ℝ, (∀ i, integral (a i)) → energy a ≤ 1024*Fintype.card V →
    |form G (d/(Fintype.card V:ℝ)) a a| ≤ 9472*√(d:ℝ)*Fintype.card V

lemma approximate (H : test G d) (ht : 10 ≤ x)
    (P : quadratic G (d/(Fintype.card V:ℝ)) ((x+1)*√(d:ℝ)))
    (hv : energy f = 1024*Fintype.card V) :
    |form G (d/(Fintype.card V:ℝ)) f f| ≤ x*√(d:ℝ)*energy f := by
  let r := d/(Fintype.card V:ℝ)
  choose a ha using fun i => round (f i)
  let b (i : V) := f i-a i
  let c := (x+1)*√(d:ℝ)
  have hc : 0 ≤ c := mul_nonneg (by linarith) (sqrt_nonneg _)
  have he : energy a ≤ 1024*Fintype.card V :=
    (sum_le_sum fun i _ => (ha i).2.1).trans_eq hv
  have hb : energy b ≤ Fintype.card V := by
    refine (sum_le_sum fun i _ => (ha i).2.2).trans_eq ?_
    simp
  have h₁ := H a (fun i => (ha i).1) he
  have h₂ := (P b).trans (mul_le_mul_of_nonneg_left hb hc)
  have h₃ := polar P a (fun i => 32*b i)
  have hw : form G r a (fun i => 32*b i) = 32*form G r a b := by
    simp only [form,mul_left_comm _ (32:ℝ),← mul_sum]
  change 2*|form G r a _| ≤ c*_ at h₃
  rw [hw,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 32),PolarBS50.scale] at h₃
  have h₄ : 2*|form G r a b| ≤ 64*c*Fintype.card V := by
    linarith only [h₃,mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left hb hc]
  have hi : form G r f f = form G r a a + form G r b b + 2*form G r a b := by
    simpa only [show (fun i => a i+b i) = f by funext i; unfold b;ring,
      one_pow,one_mul,mul_one] using expand G r 1 1 a b
  rw [hv]
  change |form G r f f| ≤ _
  rw [hi]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold r c at *
  linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ √(d:ℝ)*Fintype.card V),show 0 ≤ √(d:ℝ)*Fintype.card V by positivity]

end RoundBS50
#print axioms RoundBS50.approximate
