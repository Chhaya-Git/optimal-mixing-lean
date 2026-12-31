module
public import MaskBQ50

@[expose] public section

/-! The rectangular estimate is separately linear in the two activation profiles. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace RawBQ50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r x D A B L z : ℝ}

open MaskBQ50

theorem raw (hl : 0 ≤ ℓ) (H : CodeBP50.test d k ℓ G)
    (s : V → Bool) (t : V → Bool × Fin k)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1) :
    form G (d/(Fintype.card V:ℝ)) (fun i => p i*CodeBP50.sign (s i))
        (fun i => a i*value (t i)) ≤
      cost ℓ (d/(Fintype.card V:ℝ)) k (∑ i, p i)
        (∑ j, a j*value (t j)^2) ((∑ i, p i) + ∑ j, a j) := by
  let r := d/(Fintype.card V:ℝ)
  have he := LinearBQ50.extend (testMatrix G r s t) hp hu ha hb
    (fun X Y => rectangle s t X Y hl H)
  have h₁ (i j : V) : p i*(a j*testMatrix G r s t i j) =
      matrix G r i j * (p i*CodeBP50.sign (s i)) * (a j*value (t j)) -
        r/k*p i*(a j*value (t j)^2) := by
    unfold testMatrix
    ring
  simp only [h₁,sum_sub_distrib,← mul_sum,← sum_mul] at he
  rw [cost,← sub_le_iff_le_add]
  exact he

def colorSign (x : ℝ) : Bool := decide (x < 0)

lemma sign (x : ℝ) : |x| * CodeBP50.sign (colorSign x) = x := by
  by_cases h : x < 0
  · simp [colorSign,CodeBP50.sign,h,abs_of_neg h]
  simp [colorSign,CodeBP50.sign,h,abs_of_nonneg (not_lt.mp h)]

lemma represent (hk : 1 ≤ k) (hy : 0 ≤ x) (hu : |z| ≤ k)
    (hl : z ≠ 0 → 1 ≤ |z|) :
    ∃ (t : Bool × Fin k) (p : ℝ), 0 ≤ p ∧ p ≤ x ∧
      p*value t = x*z ∧ p*value t^2 ≤ 2*(x*z^2) := by
  by_cases hz : z = 0
  · exact ⟨(false,⟨0,hk⟩),0,le_rfl,hy,by simp [hz],by simp [hz]⟩
  let j := ⌈|z|⌉₊
  have hp := abs_pos.mpr hz
  have hs : 0 < j := Nat.ceil_pos.mpr hp
  have hv : j ≤ k := Nat.ceil_le.mpr hu
  have he : |z| ≤ j := Nat.le_ceil _
  have hh : (j:ℝ) ≤ 2*|z| := by linarith only [hl hz,
    show (j:ℝ) < |z|+1 from Nat.ceil_lt_add_one hp.le]
  let t : Bool × Fin k := (colorSign z,⟨j-1,by omega⟩)
  have ht : value t = CodeBP50.sign (colorSign z) * j := by
    change _ * ((↑(j-1:ℕ):ℝ)+1) = _
    rw [← Nat.cast_add_one,Nat.sub_add_cancel hs]
  have heq : x*|z|/j * value t = x*z := by
    rw [ht,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity),mul_assoc,sign]
  refine ⟨t,x*|z|/j,by positivity,(div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left he hy),heq,?_⟩
  have ht₂ : value t^2 = (j:ℝ)^2 := by
    rw [ht,mul_pow,show CodeBP50.sign (colorSign z)^2 = 1 by unfold CodeBP50.sign;split <;> norm_num,
      one_mul]
  rw [ht₂,pow_two,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x*|z|),
    congrArg (fun u => x*u) (sq_abs z)]

end RawBQ50
#print axioms RawBQ50.raw
#print axioms RawBQ50.represent
