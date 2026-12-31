module
public import InternalZ50

@[expose] public section

/-! An elementary estimate of the loss in the insertion
probability. The row size restriction enters only through u. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace RateZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ExchangeZ50 TicketZ50
variable {u : ℕ} {ε : ℝ}

lemma ratio (hd : 0 < d) (hu : 2*(u+d+2) ≤ n) :
    rate n d u =
    (((d:ℝ)-1)*((n:ℝ)-2*(u+d+2))) / (((d:ℝ)-1)*((n:ℝ)-2*(u+d+2))+n^2) := by
  unfold rate tickets
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 1 ≤ d from hd),Nat.cast_mul,
    Nat.cast_sub hu]
  push_cast
  have he : 0 < (d:ℝ) := by positivity
  rw [show (d:ℝ)*(d-1)*((n-2*(u+d+2))*d) =
    d^2*((d-1)*((n:ℝ)-2*(u+d+2))) by ring, mul_pow,mul_comm ((n:ℝ)^2),← mul_add]
  exact mul_div_mul_left _ _ (by positivity)

lemma arithmetic {d n a : ℝ} (hd : 1 ≤ d) (hn : 0 < n) (ha : 0 ≤ a) (hu : a ≤ n)
    (he : 1/d + (a+d)/n ≤ ε) (he' : ε ≤ 1) :
    (1-ε)*(d/n) ≤ (d-1)*(n-a)/((d-1)*(n-a)+n^2) := by
  let t := (d-1)*(n-a)
  have hd₀ : 0 < d := by linarith
  have ht : 0 ≤ t := mul_nonneg (by linarith) (by linarith)
  have ht' : t ≤ d*n :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hd₀.le
  have hp : 0 < t+n^2 := by positivity
  apply (le_div_iff₀ hp).mpr
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hn]
  have h := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (1-ε)*d from
    mul_nonneg (sub_nonneg.mpr he') hd₀.le)
  have hs : n + (a+d)*d ≤ ε*d*n := by
    field_simp at he
    linarith only [he]
  have hε : 0 ≤ ε := by exact (by positivity : 0 ≤ 1/d+(a+d)/n).trans he
  dsimp [t] at *
  linarith only [h,mul_le_mul_of_nonneg_right hs hn.le,show 0 ≤ ε*d^2*n by positivity,
    show 0 ≤ a*n by positivity]

theorem lower (hn : 0 < n) (hd : 0 < d) (he : 1/(d:ℝ) + (2*(u:ℝ)+3*d+4)/n ≤ ε)
    (he' : ε ≤ 1) :
    (1-ε)*((d:ℝ)/n) ≤ rate n d u := by
  have hv : 2*((u:ℝ)+d+2) ≤ n := by
    have h₁ : (2*(u:ℝ)+3*d+4)/n ≤ 1 := by linarith [show 0 ≤ 1/(d:ℝ) by positivity]
    rw [div_le_one (by positivity : 0 < (n:ℝ))] at h₁
    linarith
  rw [ratio hd (show 2*(u+d+2) ≤ n by exact_mod_cast hv)]
  exact arithmetic (by exact_mod_cast hd) (by positivity) (by positivity) hv
    (by convert he using 1; ring) he'

end RateZ50
#print axioms RateZ50.lower
