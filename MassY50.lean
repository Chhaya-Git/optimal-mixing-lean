module
public import LayerY50

@[expose] public section

/-! The binomial distribution has a mode at m when (n+1)p=m. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace MassY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open PatternY50

def bin (p : ℝ) (n k : ℕ) := (n.choose k:ℝ) * weight p n k

lemma total (p : ℝ) (n : ℕ) : (∑ k ∈ range (n+1), bin p n k) = 1 := by
  have h := add_pow p (1-p) n
  rw [add_sub_cancel,one_pow] at h
  rw [h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma next (p : ℝ) (hk : k < n) :
    bin p n (k+1) * ((k+1)*(1-p)) = bin p n k * (((n:ℝ)-k)*p) := by
  have h : (n.choose (k+1):ℝ) * (k+1) = (n.choose k:ℝ) * ((n:ℝ)-k) := by
    exact_mod_cast (show ((n.choose (k+1) * (k+1):ℕ):ℝ) =
      (n.choose k:ℝ) * ((n:ℝ)-k) by rw [Nat.choose_succ_right_eq,Nat.cast_mul,
        Nat.cast_sub hk.le])
  have ht := congrArg (fun z => z * (p^(k+1)*(1-p)^(n-k))) h
  unfold bin weight
  rw [show n-k=n-(k+1)+1 by omega,pow_succ,pow_succ] at ht
  rw [show n-k=n-(k+1)+1 by omega,pow_succ,pow_succ]
  linarith only [ht]

variable (hp : 0 ≤ p) (hp' : p < 1) (hm : ((n:ℝ)+1)*p = m)
include hp hp' hm

lemma side (hk : k < n) :
    (k < m → bin p n k ≤ bin p n (k+1)) ∧
    (m ≤ k → bin p n (k+1) ≤ bin p n k) := by
  have ht : 0 < ((k:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hp')
  have h₀ : 0 ≤ bin p n k := by
    unfold bin weight
    have := sub_pos.mpr hp'
    positivity
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ ht
    rw [next p hk]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hm,show (k:ℝ)+1 ≤ m by exact_mod_cast h]) h₀
  intro h
  apply le_of_mul_le_mul_right _ ht
  rw [next p hk]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hm,show (m:ℝ) ≤ k by exact_mod_cast h]) h₀

lemma mode (hmn : m ≤ n) (hk : k ≤ n) : bin p n k ≤ bin p n m := by
  rcases le_total k m with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      exact ((side hp hp' hm (h.trans_le hmn)).1 h).trans (ih (by omega))
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    exact ((side hp hp' hm hk).2 h).trans (ih (by omega))

theorem lower (hmn : m ≤ n) : 1 ≤ ((n:ℝ)+1)*bin p n m := by
  have he := sum_le_sum (s:=range (n+1)) fun k hk =>
    mode hp hp' hm hmn (Nat.le_of_lt_succ (mem_range.mp hk))
  simpa only [total,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] using he

end MassY50
#print axioms MassY50.lower
