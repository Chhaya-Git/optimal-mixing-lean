module
public import CenterBW50

@[expose] public section

/-! For the largest entries the absolute column bound suffices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace ExtremeBW50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open BudgetBV50

lemma column (hr : ∀ x, (G.nb x).card=d) (hn : 0 < (Fintype.card V:ℝ)) (x : V) :
    ∑ i, |matrix G (d/(Fintype.card V:ℝ)) i x| ≤ 2*d := by
  let r := d/(Fintype.card V:ℝ)
  have he (i : V) : |matrix G r i x| ≤ (if i ∈ G.nb x then (1:ℝ) else 0) + r := by
    rw [RowBQ50.symmetric,matrix]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by unfold r; positivity : 0 ≤ r)]
    split <;>simp
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_add_distrib,Fintype.sum_ite_mem _ (fun _ => (1:ℝ)),sum_const,sum_const,card_univ,hr,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,show (Fintype.card V:ℝ)*r=d from mul_div_cancel₀ _ hn.ne',two_mul]

theorem bound (H : Range (Fintype.card V) d q ℓ) (hr : ∀ x, (G.nb x).card=d)
    (hf : ∀ x, f x ≠ 0 → cap d ℓ ≤ |f x|) (hg : ∀ x, |g x| ≤ ℓ^6) :
    2*|form G (d/(Fintype.card V:ℝ)) g f| ≤ √(d:ℝ)/100*energy f := by
  have hd := H.data.hd
  have hl := H.data.hℓ
  let r := d/(Fintype.card V:ℝ)
  rw [form,sum_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [energy,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : (∑ i, |matrix G r i x * g i * f x|) ≤ 2*d*(ℓ^6*|f x|) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (column hr H.data.hn x) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      rw [abs_mul,abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _))
        (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans he)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  by_cases hx : f x=0
  · simp [hx]
  have ht : 400*ℓ^6 ≤ ℓ^12 := by
    linarith only [mul_le_mul_of_nonneg_right H.data.hl (by positivity : 0 ≤ ℓ^6),
      pow_le_pow_right₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 7 ≤ 12),
      show 0 ≤ ℓ^6 by positivity]
  have hh := hf _ hx
  unfold cap at hh
  rw [← sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ √(d:ℝ)*|f x|),
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (d:ℝ)*|f x|),
    congrArg (fun a => a*ℓ^12*|f x|) (Real.sq_sqrt hd.le)]

end ExtremeBW50
#print axioms ExtremeBW50.bound
