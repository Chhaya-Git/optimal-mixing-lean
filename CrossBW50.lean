module
public import MeanBW50
public import PulsesBV50

@[expose] public section

/-! Control the interaction of low coordinates with the sparse vector. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace CrossBW50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open ScoreBV50 SpikesBV50 MeanBW50 TallBU50

lemma split (G : Network V) (hd : 0 < d) (hf : ∀ x, g x ≠ 0 → f x=0) :
    let X := zeros f
    let r := d/(Fintype.card V:ℝ)
    form G r g f = √(d:ℝ)*(∑ x ∈ X, g x*res G X d f x) +
      (∑ x ∈ X, g x)*(avg G X f-r*∑ i, f i) := by
  intro X r
  rw [form_rows]
  conv => rhs;rw [mul_sum,sum_mul,← sum_add_distrib]
  conv => rhs; rw [show X=zeros f by rfl,zeros,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [res]
    have he : 0 < √(d:ℝ) := by positivity
    field_simp
    ring
  rename_i hx
  rw [not_ne_iff.mp (mt (hf x) hx),zero_mul]

lemma correction (H : Range (Fintype.card V) d q ℓ) (hb : CodeBP50.event d ℓ G)
    (W : Spike f d ℓ) (hr : ∀ x, (G.nb x).card=d) (hg : ∀ x, |g x| ≤ ℓ^6) :
    |(∑ x ∈ zeros f, g x)*(avg G (zeros f) f-d/(Fintype.card V:ℝ)*∑ i, f i)| ≤
      √(d:ℝ)*Fintype.card V := by
  have hh : 0 < ((zeros f).card:ℝ) := by linarith [H.data.hn,(support H W).1]
  have he : |∑ x ∈ zeros f, g x| ≤ ℓ^6*(zeros f).card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hg x)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rw [mul_assoc,← abs_of_pos hh,← abs_mul,center hr H.data.hn f hh,abs_neg]
  exact MeanBW50.small H hb W

theorem small (H : Range (Fintype.card V) d q ℓ) (hb : CodeBP50.event d ℓ G)
    (hp : PulsesBV50.event d ℓ G) (W : Spike f d ℓ)
    (hr : ∀ x, (G.nb x).card=d) (hg : ∀ x, |g x| ≤ ℓ^6)
    (hf : ∀ x, g x ≠ 0 → f x=0) :
    2*|form G (d/(Fintype.card V:ℝ)) g f| ≤
      √(d:ℝ)*(66/100*energy f + 5/3*energy g + 7*Fintype.card V) := by
  have he : 2*|∑ x ∈ zeros f, g x*res G (zeros f) d f x| ≤
      3/5*score G (zeros f) d (ℓ^6) f + 5/3*energy g := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    have ha (x : V) : 2*|g x*res G (zeros f) d f x| ≤
        3/5*ClipBV50.clip (ℓ^6) (res G (zeros f) d f x) + 5/3*g x^2 := by
      rw [abs_mul,← mul_assoc]
      exact ClipBV50.cross (hg x) _
    refine (sum_le_sum fun x _ => ha x).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by norm_num))
  rw [CrossBW50.split G (Nat.cast_pos.mp H.data.hd) hf]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have hx := hp f W
  unfold FixedBV50.level at hx
  linarith only [correction H hb W hr hg,mul_le_mul_of_nonneg_left he (sqrt_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left hx (sqrt_nonneg (d:ℝ)),show 0 ≤ √(d:ℝ)*Fintype.card V by positivity]

end CrossBW50
#print axioms CrossBW50.small
