module
public import InitialPair111

@[expose] public section

/-! Under the transition scale, even a common 10^4 ℓ²/q estimate on
the singleton ratios and their scaled Lipschitz constants spends at
most one hundredth of the marginal budget. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {ℓ r L B : ℝ}

theorem Scale.initial_price111 (H : Scale (d+1) q ℓ r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hl : L ≤ 10^4*ℓ^2/q) (hb : B ≤ 10^4*ℓ^2/q) :
    ((d:ℝ)+1)/2 * ((72*L^2 + 36*B^2/(tol q)^2)/((q:ℝ)-1)) ≤ tol q / 100 := by
  have hq := H.qp
  have hq' : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  obtain ⟨ht,ht',_⟩ := H.tol_bounds
  have h₁ : ((d:ℝ)+1)/2 / ((q:ℝ)-1) ≤ ℓ := by
    rw [div_le_iff₀ hq']
    have h := H.eqn
    rw [Nat.cast_succ] at h
    linarith only [h,mul_le_mul_of_nonneg_right H.high hq.le,
      mul_le_mul_of_nonneg_left H.many hℓ.le,hℓ]
  have h₂ : log ℓ ≤ ℓ/1000 := by
    have h := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h
    linarith only [h,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  have h₃ : 10^13*ℓ^5 ≤ (tol q)^3*(q:ℝ)^2 := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,
      tol,log_rpow hq]
    push_cast
    linarith only [h₂,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  have h₄ : 72*L^2 + 36*B^2/(tol q)^2 ≤ 108*(10^4*ℓ^2/q)^2/(tol q)^2 := by
    rw [le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    linarith only [pow_le_pow_left₀ hL hl 2,pow_le_pow_left₀ hB hb 2,
      mul_le_of_le_one_right (sq_nonneg L) (pow_le_one₀ ht.le ht' (n:=2))]
  rw [←mul_div_assoc,mul_div_right_comm]
  refine (mul_le_mul h₁ h₄ (by positivity) hℓ.le).trans ?_
  field_simp
  linarith only [h₃,pow_nonneg hℓ.le 5]

theorem initial_scale111 {t : Cell q → ℝ} {s : Cell q} {I J : Finset (Fin q)}
    (H : Scale (d+1) q ℓ r) (ht : Law t) (hs : ∀ b, 0 < t b → compat s b)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hl : L ≤ 10^4*ℓ^2/q) (hb : B ≤ 10^4*ℓ^2/q)
    (hI : RatioControl111 d (lineRow t) s.1 I ((q:ℝ)-1) (tol q) L B)
    (hJ : RatioControl111 d (lineCol t) s.2 J ((q:ℝ)-1) (tol q) L B) :
    |subsetSlope111 (d+1) I J t 0| ≤ tol q / 100 * Mzero s t := by
  have hm : 0 ≤ Mzero s t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hp,hu,_⟩ := H.tol_bounds
  exact (initial_mzero111 ht hs (by linarith only [H.many]) hp hu hL hB hI hJ).trans
    (mul_le_mul_of_nonneg_right (H.initial_price111 hL hB hl hb) hm)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.initial_price111
#print axioms PaperB.Overlap107.initial_scale111
