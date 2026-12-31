module
public import ClipBV50

@[expose] public section

/-! Exponential moments for a row of independent stub labels. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace RowBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open ClipBV50

def second (p a : I → ℝ) := ∑ i, p i * a i^2

def value (d : ℕ) (b : ℝ) (a : I → ℝ) (w : Fin d → I) :=
  ((∑ j, a (w j)) - d*b)/√(d:ℝ)

lemma positive (h : Law p) (a : I → ℝ) : 0 ≤ second p a :=
  sum_nonneg fun _ _ => mul_nonneg (h.nonneg _) (sq_nonneg _)

lemma single (h : Law p) (ht : ∀ i, |t*a i| ≤ 1/100) :
    ∑ i, p i * exp (t*a i) ≤ exp (t*TiltBO50.E p a + 51/100*t^2*second p a) := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (PairBS50.sharp (ht i))
    (h.nonneg _)).trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  simp only [mul_add,mul_one,mul_pow,mul_left_comm (p _) t,
    mul_left_comm (p _) (51/100),mul_left_comm (p _) (t^2),sum_add_distrib,← mul_sum,h.total]
  unfold TiltBO50.E second
  exact le_of_eq (by ring)

lemma exponential (h : Law p) (hd : 0 < d) (ht : ∀ i, |t/√(d:ℝ)*a i| ≤ 1/100) :
    DrawO50.E p (fun w : Fin d → I => exp (t*value d (TiltBO50.E p a) a w)) ≤
      exp (51/100*t^2*second p a) := by
  let z := t/√(d:ℝ)
  have he (w : Fin d → I) :
      weight p w * exp (t*value d (TiltBO50.E p a) a w) =
      (∏ j, p (w j)*exp (z*a (w j))) * exp (-(z*(d*TiltBO50.E p a))) := by
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum,mul_assoc,← exp_add]
    unfold weight value z
    congr 2
    ring
  simp only [DrawO50.E,he,← sum_mul]
  rw [factor (fun _ : Fin d => fun i => p i*exp (z*a i)),prod_const,card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (h.nonneg _) (exp_pos _).le))
      (single h ht) d) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]
  have hv : (d:ℝ)*z^2=t^2 := by
    unfold z
    rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  change exp ((d:ℝ)*(z*TiltBO50.E p a + 51/100*z^2*second p a)+_) = _
  congr 1
  linarith only [congrArg (·*second p a) hv]

lemma linear (hx : 0 ≤ x) (hu : x ≤ 1/100) : exp (51/100*x) ≤ 1+52/100*x := by
  have he := PairBS50.sharp (x:=51/100*x)
    (by rw [abs_of_nonneg (by positivity)];linarith)
  linarith only [he,hx,mul_le_mul_of_nonneg_right hu hx]

theorem row (h : Law p) (hd : 0 < d) (ht : ∀ i, |t/√(d:ℝ)*a i| ≤ 1/100)
    (hp : 0 ≤ t) (hL : 4*t*L ≤ 1/1000) (hv : t^2*second p a ≤ 1/100) :
    DrawO50.E p (fun w : Fin d → I => exp (t^2*clip L (value d (TiltBO50.E p a) a w))) ≤
      exp (11/10*t^2*second p a) := by
  let v := value d (TiltBO50.E p a) a
  have he (x : ℝ) : exp (t^2*clip L x) ≤ 1 + 21/20*(exp (t*x)+exp (-t*x)-2) := by
    rw [neg_mul];exact twist hp hL _
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (he (v w))
    (DrawO50.positive h _)).trans ?_
  have hn (i : I) : |-t/√(d:ℝ)*a i| ≤ 1/100 := by rw [neg_div,neg_mul,abs_neg];exact ht i
  have hs := linear (mul_nonneg (sq_nonneg t) (positive h a)) hv
  have h₁ := (exponential h hd ht).trans (by rw [mul_assoc])
  have h₂ := exponential h hd hn
  rw [neg_sq,mul_assoc (51/100:ℝ)] at h₂
  have h₃ := DrawO50.total h (Fin d)
  have h₄ := add_one_le_exp (11/10*t^2*second p a)
  unfold DrawO50.E at h₁ h₂ h₃
  simp only [v,mul_add,mul_one,mul_left_comm _ (21/20:ℝ),mul_sub,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at *
  linarith only [h₁,h₂,h₃,h₄,hs,mul_nonneg (sq_nonneg t) (positive h a)]

end RowBV50
#print axioms RowBV50.row
