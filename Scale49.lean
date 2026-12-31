module
public import Graph49

@[expose] public section

/-! Numerical envelope in terms of R = ℓ⁴ and t = √d.
It is enough that t ≥ R^128, already forced by the frame. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Operator49 Weights49
namespace Scale49
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ R t : ℝ} {q : ℕ}

structure Scale (ℓ : ℝ) (q : ℕ) (R t : ℝ) : Prop where
  big : 10^20 ≤ R
  wide : R^128 ≤ t
  pos : 0 < t
  d : exp ℓ = t^2
  ratio : exp ℓ / Size45.D ℓ ≤ R/500
  inv : 0 ≤ 1 / Terminal48.b ℓ
  cost : 1 / Terminal48.b ℓ ≤ R^3 / t^2
  log : Real.log q + 4 ≤ R
  log_nn : 0 ≤ Real.log q + 4

lemma wide (hl : 10^36 ≤ ℓ) : (ℓ^4)^128 ≤ Real.sqrt (exp ℓ) := by
  have hp : 0 ≤ ℓ := by linarith
  have h : ℓ ≤ exp (ℓ / 1024) := by
    have h1 := Real.pow_div_factorial_le_exp (ℓ / 1024) (by positivity) 2
    norm_num [Nat.factorial] at h1
    linarith only [hp,h1,mul_le_mul_of_nonneg_right hl hp]
  rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, ← pow_mul]
  refine (pow_le_pow_left₀ hp h 1024).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

lemma ratio (hl : 10^36 ≤ ℓ) : exp ℓ / Size45.D ℓ ≤ (ℓ^4)/500 := by
  have h0 : 0 < ℓ := by linarith
  have hD := (Resolve45.constants hl).2.1
  have h := Nat.lt_floor_add_one (exp ℓ / (2 * ℓ^3))
  change exp ℓ / (2 * ℓ^3) < (Size45.D ℓ:ℝ) + 1 at h
  have h16 : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower hl
  have h4 : exp ℓ / (2 * ℓ^3) ≤ 2 * (Size45.D ℓ:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)] at h4
  rw [div_le_iff₀ hD]
  have h2 : 2000 ≤ ℓ := by linarith
  linarith only [h4,mul_le_mul_of_nonneg_right h2
    (show 0 ≤ ℓ^3 * (Size45.D ℓ:ℝ) by positivity)]

lemma log_bound (H : Frame G L ℓ K) : Real.log (Fintype.card C) + 4 ≤ ℓ^4 := by
  have hp := H.pos
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have hk := H.hK
  have hpK : 0 < K := by linarith
  have hB : 1 ≤ 3 * B := by
    unfold B; linarith [Real.add_one_le_exp 400]
  have hK : K ≤ ℓ := by
    have h : K ≤ 3*B*K := le_mul_of_one_le_left hpK.le hB
    linarith only [H.size, hk, pow_le_pow_left₀ hpK.le h 2, le_self_pow₀ hk (by decide : 2 ≠ 0)]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [H.min] : (2:ℝ) ≤ ℓ)
  have hq : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr H.hq
  have hw := Real.log_le_log (mul_pos hq (exp_pos _)) H.win
  rw [Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp, Real.log_mul hpK.ne' hp.ne'] at hw
  have h' : 10 * ℓ ≤ ℓ^4 := by
    have h3 : 10 ≤ ℓ^3 := by linarith [H.min, le_self_pow₀ h1 (by decide : 3 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right h3 hp.le]
  linarith [H.threshold, Real.log_le_sub_one_of_pos hpK,
    Real.log_le_sub_one_of_pos hp, Real.log_nonneg h1]

lemma of_frame (H : Frame G L ℓ K) :
    Scale ℓ (Fintype.card C) (ℓ^4) (Real.sqrt (exp ℓ)) := by
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have hp := H.pos
  have hd := Real.sq_sqrt (exp_pos ℓ).le
  refine ⟨by linarith [H.min, le_self_pow₀ h1 (by decide : 4 ≠ 0)], wide H.min,
    by positivity, hd.symm, ratio H.min, (one_div_pos.mpr (Terminal48.b_pos hp)).le, ?_,
    log_bound H, add_nonneg (Real.log_nonneg (by exact_mod_cast H.hq)) (by norm_num)⟩
  rw [hd, Terminal48.b]
  field_simp
  have h2 : 2 ≤ ℓ^2 := by linarith [H.min, le_self_pow₀ h1 (by decide : 2 ≠ 0)]
  exact h2

variable (s : Scale ℓ q R t)
include s

lemma r1 : 1 ≤ R := by linarith [s.big]
lemma t1 : 1 ≤ t := (one_le_pow₀ (r1 s)).trans s.wide

lemma d_bound : drow ℓ ≤ R := by
  rw [drow, div_mul_eq_mul_div, mul_div_assoc]
  linarith [s.ratio,s.big]

lemma rho_bound : Rate48.rho ℓ ≤ R/t := by
  have hp := s.pos
  rw [div_eq_mul_inv R, ← div_eq_mul_inv, le_div_iff₀ hp, Rate48.rho, div_mul_eq_mul_div,
    mul_assoc, s.d, Real.sqrt_sq hp.le, ← sq, ← s.d, mul_div_assoc]
  linarith [s.ratio]

lemma geom (n : ℕ) (hn : (n:ℝ) ≤ R) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) :
    ∑ i ∈ range n, r^i ≤ R^(n+1) := by
  have h := r1 s
  calc
    _ ≤ ∑ _i ∈ range n, R^n := sum_le_sum fun i hi =>
      (pow_le_pow_left₀ hr hr' i).trans (pow_le_pow_right₀ h (mem_range.mp hi).le)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right hn (pow_nonneg (by linarith) _)

lemma walk : walkSum ℓ ≤ R^5 := by
  have h : exp ℓ / (2 * (Size45.D ℓ:ℝ)) ≤ R := by
    rw [mul_comm (2:ℝ), ← div_div]
    linarith [s.ratio,s.big]
  exact geom s 4 (by norm_num; linarith [s.big]) (by positivity) h

lemma limit : Centre48.limit ℓ ≤ R^7 := by
  have h := r1 s
  have hp : 0 ≤ R := by linarith
  have h₂ : 2 * exp ℓ / (Size45.D ℓ:ℝ) ≤ R := by
    rw [mul_div_assoc]; linarith [s.ratio,s.big]
  have h₃ : 1 + R * R^5 ≤ R^7 := by
    linarith only [show 1 ≤ R^6 from one_le_pow₀ h,mul_le_mul_of_nonneg_right s.big (pow_nonneg hp 6)]
  exact (add_le_add le_rfl (mul_le_mul h₂ (walk s)
    (by unfold walkSum; positivity) hp)).trans h₃

lemma rate : Graph48.rate q ℓ ≤ R^4 / t^2 := by
  rw [Graph48.rate, ← mul_one_div]
  exact (mul_le_mul s.log s.cost s.inv (by linarith [s.big])).trans_eq (by ring)

lemma term (n : ℕ) (hn : n ≤ 32) :
    (1 + exp ℓ)^n * (2 * Rate48.rho ℓ^(2*n+2)) ≤ R^(2*n+3) := by
  have h := r1 s
  have ht := t1 s
  have hp := s.pos
  have hd : 1 + exp ℓ ≤ 2 * t^2 := by
    rw [s.d]
    linarith [show 1 ≤ t^2 from one_le_pow₀ ht]
  have hr := Rate48.nn ℓ
  have hpR : 0 < R := by linarith
  calc
    _ ≤ (2 * t^2)^n * (2 * (R/t)^(2*n+2)) := by gcongr; exact rho_bound s
    _ = R^(2*n+2) * (2^(n+1) / t^2) := by
      rw [div_pow, pow_add t, mul_pow, pow_succ (2:ℝ), pow_mul t]
      field_simp
    _ ≤ _ := by
      rw [show 2*n+3 = (2*n+2)+1 by omega, pow_succ R (2*n+2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (div_le_self (by positivity) (show 1 ≤ t^2 from one_le_pow₀ ht)).trans ?_
      linarith only [pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show n+1 ≤ 33 by omega),s.big]

theorem W (n : ℕ) (hn : n ≤ 32) : wrow ℓ n ≤ R^(2*n+4) := by
  have hn' : ((2*n+2:ℕ):ℝ) ≤ R := by
    have : ((2*n+2:ℕ):ℝ) ≤ 66 := by exact_mod_cast (by omega : 2*n+2 ≤ 66)
    linarith [s.big]
  have h := geom s _ hn' (dnn ℓ) (d_bound s)
  have hr := r1 s
  refine (add_le_add h (term s n hn)).trans ?_
  rw [show 2*n+4 = (2*n+3)+1 by omega, pow_succ R (2*n+3)]
  linarith only [mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith [s.big])
    (pow_nonneg (by linarith : 0 ≤ R) (2*n+3))]

end Scale49
#print axioms Scale49.of_frame
#print axioms Scale49.W
