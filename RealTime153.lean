module
public import Main152

@[expose] public section

/-! Explicit multiplicative bounds on the least total variation time.
The initial mismatch and the single-site correlation give separate
bounds. Adding them gives the logarithm of n divided by the tolerance. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] {G : Network V} {q d n k : ℕ} {η : ℝ}

theorem start_cost153 (hn : 2^18 ≤ n) (hd : 2 ≤ d)
    (h : cost151 n d < k) :
    (n:ℝ) * (log n + log 2) ≤ 3*d*(k:ℝ) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := log_nonneg (show 1 ≤ (d:ℝ)-1 by linarith only [hd'])
  have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ := log_le_log (show (0:ℝ) < 2^18 by positivity)
    (show (2:ℝ)^18 ≤ n by exact_mod_cast hn)
  rw [log_pow] at h₃
  have h₄ : 2 * (log (n:ℝ) + log 2) ≤
      3 * (log n + log ((d:ℝ)-1) - log 32 - 1/16) := by
    rw [show log 32 = 5*log 2 by
      rw [show (32:ℝ) = 2^5 by norm_num, log_pow]
      norm_num]
    norm_num at h₃ h₂
    linarith only [h₁,h₂,h₃]
  unfold cost151 at h
  have hcost := (div_lt_iff₀ (by positivity : 0 < 2*(d:ℝ))).mp h
  linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) n),hcost]

theorem tolerance_cost153 (hn : 2 ≤ n) (hq : 2 ≤ q)
    (he : 0 < η) (hu : η ≤ 1/4)
    (h : ((n:ℝ)-1)*log (1/((q:ℝ)/(q-1)*η)) ≤ k) :
    (n:ℝ) * (-log η - log 2) ≤ 2*(k:ℝ) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)-1 := by linarith only [hq']
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hratio : (q:ℝ)/(q-1) ≤ 2 :=
    (div_le_iff₀ hp).mpr (by linarith only [hq'])
  have he' : 0 < (q:ℝ)/(q-1)*η := by positivity
  have hlog : log (1/(2*η)) ≤ log (1/((q:ℝ)/(q-1)*η)) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le he'
      (mul_le_mul_of_nonneg_right hratio he.le))
  have hp' : 0 ≤ log (1/(2*η)) :=
    log_nonneg ((one_le_div (by positivity : 0 < 2*η)).mpr (by linarith only [hu]))
  have hupper := (mul_le_mul_of_nonneg_left hlog
    (by linarith only [hn'] : 0 ≤ (n:ℝ)-1)).trans h
  rw [show -log η - log 2 = log (1/(2*η)) by
    rw [one_div,log_inv,log_mul (by norm_num) he.ne']
    ring]
  linarith only [hupper,mul_le_mul_of_nonneg_right hn' hp']

theorem combined153 (hn : 2^18 ≤ n) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (he : 0 < η) (hu : η ≤ 1/4)
    (h₁ : cost151 n d < k)
    (h₂ : ((n:ℝ)-1)*log (1/((q:ℝ)/(q-1)*η)) ≤ k) :
    (n:ℝ)*log ((n:ℝ)/η)/(3*(d:ℝ)+2) ≤ k := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ (by positivity),log_div hp.ne' he.ne']
  linarith only [start_cost153 hn hd h₁,tolerance_cost153 (by omega : 2 ≤ n) hq he hu h₂]

theorem ceil_time153 (hn : 2 ≤ n) (d : ℕ) (he : 0 < η) (hu : η ≤ 1/4) :
    (⌈tvTime139 d n η⌉₊:ℝ) ≤ 2*tvTime139 d n η := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1/2 ≤ log ((n:ℝ)/η) := by
    have h₀ := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h₀
    exact h₀.trans (log_le_log (by norm_num) ((le_div_iff₀ he).2 (by linarith only [hn',hu])))
  have hlo : 1 ≤ tvTime139 d n η := by
    have h₀ := common139 (n:=n) (by omega) he (by linarith only [hu])
      (c:=1) (d:=d) (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_max_right _ _))
    rw [one_mul] at h₀
    exact le_trans (by linarith only [mul_le_mul hn' h₁ (by norm_num) (Nat.cast_nonneg n)]) h₀
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hlo),hlo]

theorem order_strong153 (hn : 2^18 ≤ Fintype.card V) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (h : optimum151 G d q) {η : ℝ} (he : 0 < η) (hu : η ≤ 1/4) :
    ∃ k : ℕ, IsLeast {j | tv151 G q η j} k ∧
      (Fintype.card V:ℝ)*log ((Fintype.card V:ℝ)/η)/(3*(d:ℝ)+2) ≤ k ∧
      (k:ℝ) ≤ 2*tvTime139 d (Fintype.card V) η := by
  obtain ⟨k,hk,h₁,_,h₂,ht⟩ := h η he hu
  exact ⟨k,hk,combined153 hn hd hq he hu h₁ h₂,
    (Nat.cast_le.mpr ht).trans (ceil_time153 (by omega) d he hu)⟩

theorem order153 (hn : 10^6 ≤ Fintype.card V) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (h : optimum151 G d q) {η : ℝ} (he : 0 < η) (hu : η ≤ 1/4) :
    ∃ k : ℕ, IsLeast {j | tv151 G q η j} k ∧
      (Fintype.card V:ℝ)*log ((Fintype.card V:ℝ)/η)/(10*d) ≤ k ∧
      (k:ℝ) ≤ 2*tvTime139 d (Fintype.card V) η := by
  obtain ⟨k,hk,hlow,ht⟩ := order_strong153 (by omega) hd hq h he hu
  refine ⟨k,hk,?_,ht⟩
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mp hlow).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hd']) (Nat.cast_nonneg _))

#print axioms PaperB.Overlap107.start_cost153
#print axioms PaperB.Overlap107.tolerance_cost153
end PaperB.Overlap107
#print axioms PaperB.Overlap107.combined153
#print axioms PaperB.Overlap107.ceil_time153
#print axioms PaperB.Overlap107.order_strong153
#print axioms PaperB.Overlap107.order153
