module
public import TailBT50

@[expose] public section

/-! A cost of two logarithms per vertex covers the smaller set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 ScopeH50 EnsembleY50 GraphY50 EdgesT50 UnionBD50
namespace ScalarBT50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {s t n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open TailBT50

def fit (n d s t : ℕ) (ℓ : ℝ) :=
  0 < s ∧ 2*ℓ*s ≤ t ∧ (n:ℝ)*ℓ*((d:ℝ)*s/n)^2 ≤ t ∧ t ≤ n

variable (H : Data n d ℓ) (hs : fit n d s t ℓ)
include H hs

lemma numbers : s+2 ≤ t ∧ 0 < t := by
  have he : (s:ℝ)+2 ≤ t := by
    have hi : 1 ≤ (s:ℝ) := by exact_mod_cast hs.1
    linarith only [hi,hs.2.1,mul_le_mul_of_nonneg_right H.hl (Nat.cast_nonneg (α:=ℝ) s)]
  have hr : s+2 ≤ t := by exact_mod_cast he
  exact ⟨hr,by omega⟩

lemma smaller :
    price n s * ((d:ℝ)*s/n)^s ≤ exp 1 ^ t := by
  have hn := H.hn
  have hi := hs.1
  rw [price,← mul_pow,show exp 1*n/s*((d:ℝ)*s/n)=exp 1*d by field_simp,
    ← H.log,← exp_add,← exp_nat_mul,← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith only [hs.2.1,mul_le_mul_of_nonneg_right H.hl (Nat.cast_nonneg (α:=ℝ) s),Nat.cast_nonneg (α:=ℝ) s])

lemma larger :
    exp 1 * (exp 1*n/t) * (4*exp 1*d*((s:ℝ)/n)/3)^3 ≤
      1/4 * ((d:ℝ)*s/n) := by
  have hn := H.hn
  have ht := (numbers H hs).2
  have hu : exp 1 * (exp 1*n/t) * (4*exp 1*d*((s:ℝ)/n)/3)^3 =
      (64/27*(exp 1)^5)*((d:ℝ)*s/n)*((n:ℝ)*((d:ℝ)*s/n)^2/t) := by ring
  have h₁ : 64/27*(exp 1)^5 ≤ ℓ/4 := by
    have he := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5
    linarith only [he,H.min]
  rw [hu,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n:ℝ)*((d:ℝ)*s/n)^2/t)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hs.2.2.1]

theorem payment :
    price n s * price n t * (4*exp 1*d*((s:ℝ)/n)/3)^(3*t) ≤
      (t:ℝ)/n * (1/4)^t := by
  let u := (d:ℝ)*s/n
  have hn := H.hn
  have hd := H.hd
  have hi := hs.1
  have hu : 0 < u := by unfold u; positivity
  have hm : u^2 ≤ t/(n:ℝ) := by
    rw [le_div_iff₀ hn]
    linarith only [hs.2.2.1,mul_le_mul_of_nonneg_right H.hl
      (by positivity : 0 ≤ (n:ℝ)*((d:ℝ)*s/n)^2),show 0 ≤ (n:ℝ)*((d:ℝ)*s/n)^2 by positivity]
  have hc : u ≤ 1 := by
    have he := hm.trans ((div_le_one hn).mpr (Nat.cast_le.mpr hs.2.2.2))
    nlinarith
  apply le_of_mul_le_mul_right _ (pow_pos hu s)
  rw [mul_assoc (price n s),mul_right_comm,show price n t=(exp 1*n/t)^t by rfl,pow_mul]
  refine (mul_le_mul_of_nonneg_right (smaller H hs) (by positivity :
    0 ≤ (exp 1*n/t)^t * ((4*exp 1*d*((s:ℝ)/n)/3)^3)^t)).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (larger H hs) t).trans ?_
  rw [mul_pow,mul_comm ((1/4:ℝ)^t), mul_assoc]
  have hw := pow_le_pow_of_le_one hu.le hc (numbers H hs).1
  rw [pow_add,mul_comm _ (u^2)] at hw
  exact (mul_le_mul_of_nonneg_right (hw.trans (mul_le_mul_of_nonneg_right hm
    (pow_nonneg hu.le _))) (by positivity : 0 ≤ (1/4:ℝ)^t)).trans_eq (by ring)

end ScalarBT50
#print axioms ScalarBT50.payment
