module
public import JSUpperBase

@[expose] public section
noncomputable section
-- InitialScale111
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q d : ℕ} {ℓ r L B : ℝ}

theorem WideScale.initial_price111 (H : WideScale (d+1) q ℓ r) (hL : 0 ≤ L) (hB : 0 ≤ B)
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

theorem initial_scale111_wide {t : Cell q → ℝ} {s : Cell q} {I J : Finset (Fin q)}
    (H : WideScale (d+1) q ℓ r) (ht : Law t) (hs : ∀ b, 0 < t b → compat s b)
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

-- TailScale111
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem WideScale.loggap111 (H : WideScale d q ℓ r) : log ℓ ≤ ℓ/1000 := by
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hz := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
  rw [log_div hℓ.ne' (by norm_num)] at hz
  linarith only [hz,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]

theorem WideScale.quadratic111 (H : WideScale (d+2) q ℓ r) :
    ((d:ℝ)+2) * ((d:ℝ)+1) * 2 * 2 * tailCost111 q (ℓ/100) (ℓ/30) ≤ √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hd : (d:ℝ)+2 ≤ ℓ*q := by
    have he := H.eqn
    push_cast at he
    exact he.trans_le (mul_le_mul_of_nonneg_right H.high hq.le)
  have hA : ((d:ℝ)+2) * ((d:ℝ)+1) ≤ (ℓ*q)*(ℓ*q) :=
    mul_le_mul hd (by linarith only [hd]) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 2))
    (tailCost_nn111 q (ℓ/100) (ℓ/30))).trans ?_
  unfold tailCost111
  rw [show ℓ*q*(ℓ*q)*2*2*(exp (4*(ℓ/30)+4*(ℓ/100))*((q:ℝ)⁻¹)^2) =
      4*ℓ^2 * exp (4*(ℓ/30)+4*(ℓ/100)) by field_simp; ring]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_sqrt hq.le]
  push_cast
  linarith only [H.loglo,H.loggap111,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem WideScale.row_lower111 (H : WideScale (d+2) q ℓ r) {p : ℝ}
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    log (q:ℝ) - ℓ/100 ≤ (d:ℝ)*p := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have ht : tol q ≤ 1/1000 := by
    rw [←log_le_log_iff H.tol_bounds.1 (by norm_num),tol,log_rpow hq,log_div (by norm_num) (by norm_num),log_one]
    linarith only [H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have he := H.eqn
  push_cast at he
  have hv : r*((q:ℝ)-1) ≤ d := by linarith only [he,H.low]
  have hx : (999:ℝ)/1000 ≤ ((q:ℝ)-1)*p := by linarith only [(abs_le.mp hg).1,ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hp)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by linarith only [H.low]))
  linarith only [hr,H.loggap111,H.big,H.high,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

end PaperB.Overlap107

-- Cost112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {k : ℕ}

open Draw84

theorem WideScale.small_uniform112 (H : WideScale d q ℓ r) (hk : 2 ≤ k) (hu : k ≤ q) :
    (d:ℝ)*(1-1/(k:ℝ))^(d-1)/k ≤ 12*ℓ^2/q := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hq := H.qp
  have hr : 1 ≤ r := by linarith only [H.low]
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hy : r ≤ (d:ℝ)/k := by
    rw [le_div_iff₀ hp,H.eqn]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by linarith)
  have hn : 1 ≤ d := by
    have hh : (1:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast hh
  have hv : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have he : (1-1/(k:ℝ))^(d-1) ≤ exp (-(d:ℝ)/k) * exp 1 := by
    have h : 1-1/(k:ℝ) ≤ exp (-(1/(k:ℝ))) := by linarith only [add_one_le_exp (-(1/(k:ℝ)))]
    refine (pow_le_pow_left₀ hv h (d-1)).trans ?_
    rw [←exp_nat_mul,Nat.cast_sub hn,Nat.cast_one,←exp_add,exp_le_exp]
    field_simp
    linarith
  rw [mul_div_right_comm]
  rw [neg_div] at he
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ)/k by positivity)
  rw [← mul_assoc] at hx
  refine hx.trans ((mul_le_mul (decay112 hr hy)
    (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) (exp_pos _).le (by positivity)).trans ?_)
  rw [le_div_iff₀ hq]
  have hh := mul_le_mul H.high H.upper (by positivity) hl.le
  linarith only [hh]

theorem WideScale.tiny_uniform112 (H : WideScale d q ℓ r) :
    12*ℓ^2/q ≤ (tol q)^3/100 := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have ht := H.tol_bounds.1
  rw [div_le_div_iff₀ hq (by norm_num),←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) hq.ne',log_pow,log_pow,tol,log_rpow hq]
  push_cast
  linarith only [H.big,H.loglo,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<12 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ)<100 by norm_num)]

end PaperB.Overlap107

-- Short112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {k m : ℕ}

open Draw84

theorem WideScale.deck_step112 (H : WideScale d q ℓ r) (hk : 2 ≤ k) (hu : k ≤ q) :
    log (p d (k-1)) - log (p d k) ≤ (tol q)^3/25 := by
  have hd : q ≤ d := by
    have ha : (q:ℝ) ≤ d := by linarith only [H.dp,H.qp]
    exact_mod_cast ha
  have ht := (H.small_uniform112 hk hu).trans H.tiny_uniform112
  have ha := pow_le_one₀ H.tol_bounds.1.le H.tol_bounds.2.1 (n:=3)
  have h := uniform_step112 hk (hu.trans hd) (by linarith only [ht,ha])
  linarith only [h,ht]

theorem WideScale.deck112 (H : WideScale d q ℓ r) (hk : 1 ≤ k) (hm : k ≤ m) (hu : m ≤ q) :
    log (p d k) - log (p d m) ≤ ((m:ℝ)-k)*((tol q)^3/25) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hs := H.deck_step112 (show 2 ≤ m+1 by omega) hu
    rw [Nat.add_sub_cancel] at hs
    rw [Nat.cast_succ]
    linarith only [hs,ih (by omega)]

end PaperB.Overlap107

-- StartCost112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem WideScale.retain_deck112 (H : WideScale d q ℓ r) {p : Fin q → ℝ} (hp : Law p) (i : Fin q) :
    let k := max 1 (retained112 i p).card
    log (Draw84.p d k) - log (Draw84.p d (q-1)) ≤
      tol q/2 * lineCost111 ((q:ℝ)-1) i p := by
  intro k
  have hq : 2 ≤ q := by
    have ha : (2:ℝ) ≤ q := by linarith only [H.many]
    exact_mod_cast ha
  have hk : k ≤ q-1 := by
    have hc := card_le_card (retained_sub112 i p)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hc
    exact max_le (by omega) hc
  have h₁ := H.deck112 (show 1 ≤ k from le_max_left _ _) hk (Nat.sub_le q 1)
  obtain ⟨ht,hu,_⟩ := H.tol_bounds
  have h₂ := omitted112 hp (show 0 ≤ (q:ℝ)-1 by linarith only [H.many]) ht hu
    (retained_sub112 i p) (retained_bad112 i p)
  have h₃ := mul_le_mul_of_nonneg_right h₂ ht.le
  have hm : 0 ≤ lineCost111 ((q:ℝ)-1) i p := sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [k] at h₁
  linarith only [h₁,h₃,mul_nonneg ht.le hm]

end PaperB.Overlap107

-- BothExtra111
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

variable {ℓ r u : ℝ} {b : Cell q}

theorem WideScale.rem_extra111 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (I J : Finset (Fin q)) {N : ℕ} (hN : 64*ℓ ≤ N) :
    (1-exp (-10*ℓ)) * remCover111 d I J (mix111 t u) b ≤
      covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) := by
  have hq : (12:ℝ) ≤ q := by linarith only [H.many]
  obtain ⟨hm,_,hh⟩ := both_mass_good111 ht hu hb H.tol_bounds.2.1 hq
  obtain ⟨hem,hes⟩ := block_singleton111 (mix111 t u) b
  have hm' : 0 < blockMass111 (mix111 t u) {b.1} {b.2} := by rw [hem];linarith
  have he := block_extra111 (mix_law111 ht hu) hm' (I.erase b.1) (J.erase b.2) d N
  dsimp only at he
  rw [hem,hes] at he
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (remCover_nn111 (mix_law111 ht hu) d I J b)) he
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  have hp := H.qp
  have hd : (d:ℝ)*(6/(q:ℝ)) ≤ 6*ℓ := by
    have heq := H.eqn
    rw [Nat.cast_add_one] at heq
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [heq,mul_le_mul_of_nonneg_right H.high hp.le]
  linarith only [hd,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]

end PaperB.Overlap107

-- ScalarBase112
namespace PaperB.Overlap107

open Real

set_option maxHeartbeats 1600000

namespace WideScale

variable {q D d N : ℕ} {ℓ r p : ℝ} (H : WideScale D q ℓ r)

include H

theorem tiny112 : ℓ*tol q ≤ 1/1000 ∧ 10^8*ℓ^2 ≤ tol q*q := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.big]
  have ht := H.tol_bounds.1
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h
    linarith only [h,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  constructor
  · rw [←log_le_log_iff (by positivity) (by norm_num),log_mul hℓ.ne' ht.ne',
      log_div (by norm_num) (by norm_num),log_one,tol,log_rpow hp]
    linarith only [H.loglo,H.big,hlog,log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul ht.ne' hp.ne',log_pow,log_pow,tol,log_rpow hp]
  push_cast
  linarith only [H.loglo,H.big,hlog,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

theorem good_mass112 (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    p ≤ 3/(q:ℝ) := by
  have ht := H.tol_bounds.2.1
  have hq := H.qp
  have hq' : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h : ((q:ℝ)-1)*p ≤ 2 := by linarith only [(abs_le.mp hg).2,ht]
  apply le_of_mul_le_mul_left _ hq'
  rw [←mul_div_assoc,le_div_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right h hq.le,H.many]

theorem avoid112 (hd : d ≤ D) (hn : 128*ℓ ≤ (N:ℝ))
    (hp : 0 ≤ p) (h : p ≤ 24/(q:ℝ)) :
    1/2 ≤ 1-p ∧ exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)) ≤ tol q/8 := by
  have hq := H.qp
  have hw : p ≤ 1/2 :=
    h.trans ((div_le_iff₀ hq).mpr (by linarith only [H.many]))
  have hd' : (d:ℝ) ≤ ℓ*q := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [H.eqn]
    exact mul_le_mul_of_nonneg_right H.high hq.le
  have hℓ : 0 < ℓ := by linarith only [H.big]
  have h₀ : (d:ℝ)*p ≤ 24*ℓ :=
    (mul_le_mul hd' h hp (by positivity)).trans_eq (by field_simp)
  have h₁ : 32*ℓ ≤ (N:ℝ)*((1-p)/2) := by
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) N),hn]
  refine ⟨by linarith only [hw],?_⟩
  have ht := H.tol_bounds.1
  rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_div ht.ne' (by norm_num),tol,log_rpow hq]
  linarith only [h₀,h₁,H.loghi,H.big,log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]

theorem chance_miss112 (hd' : D ≤ d+4) (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    (1-p)^d ≤ 8*ℓ/q := by
  have hq := H.qp
  have ht := H.tol_bounds.1
  have hw := H.good_mass112 hg
  have hp' : p ≤ 3*tol q := by
    have h := H.tol_bounds.2.2.2
    linarith only [hw,h,show 3/(q:ℝ) = 3*(1/(q:ℝ)) by ring]
  have h₀ : r - r*tol q ≤ (D:ℝ)*p := by
    rw [H.eqn]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (show 0 ≤ r by linarith only [H.low]),
      mul_nonneg (show 0 ≤ r by linarith only [H.low]) hp]
  have h₁ : (D:ℝ) ≤ (d:ℝ)+4 := by exact_mod_cast hd'
  have h₂ : -1/2 ≤ (d:ℝ)*p-r := by
    linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hp,hp',
      H.tiny112.1,mul_le_mul_of_nonneg_right H.high ht.le,mul_le_mul_of_nonneg_right H.lp ht.le]
  have h₃ : 1/2 ≤ exp ((d:ℝ)*p-r) := by
    linarith only [h₂,add_one_le_exp ((d:ℝ)*p-r)]
  have he : exp (-(d:ℝ)*p) ≤ 2*exp (-r) := by
    have h := mul_le_mul_of_nonneg_left h₃ (exp_pos (-(d:ℝ)*p)).le
    rw [←exp_add,show -(d:ℝ)*p+((d:ℝ)*p-r) = -r by ring] at h
    linarith only [h]
  calc
    _ ≤ exp (-(d:ℝ)*p) := by
      rw [neg_mul,←mul_neg,exp_nat_mul]
      have hp₁ : p ≤ 1 := hw.trans ((div_le_iff₀ hq).mpr (by linarith only [H.many]))
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by linarith only [add_one_le_exp (-p)]) d
    _ ≤ 2*exp (-r) := he
    _ ≤ _ := (le_div_iff₀ hq).mpr (by linarith only [H.upper])

end WideScale

end PaperB.Overlap107

-- Scalar112
namespace PaperB.Overlap107

open Real

set_option maxHeartbeats 1600000

namespace WideScale

variable {q D d N : ℕ} {ℓ r : ℝ} (H : WideScale D q ℓ r)

include H

theorem k_ge112 : 1 ≤ K112 q ℓ := by
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  exact le_add_of_nonneg_right (by positivity)

theorem k_pow112 (hn' : (N:ℝ) ≤ 129*ℓ) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤ 1 + 10^5 * ℓ^2/(q:ℝ) := by
  have hk : 0 < K112 q ℓ := lt_of_lt_of_le zero_lt_one H.k_ge112
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  let x := 10^5 * ℓ^2/(q:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ hq]
    linarith only [H.tiny112.2,sq_nonneg ℓ,
      mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hq.le]
  have hlog : x/2 ≤ log (1+x) := by
    have hh := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by positivity))
    rw [log_inv] at hh
    have hi : (1+x)⁻¹ ≤ 1-x/2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hx (sub_nonneg.mpr hu)]
    linarith only [hi,hh]
  have h₁ : log (K112 q ℓ) ≤ 128*ℓ/q :=
    (log_le_sub_one_of_pos hk).trans_eq (by rw [K112,add_sub_cancel_left])
  have h₂ : 2*(N:ℝ)+8 ≤ 266*ℓ := by linarith only [hn',H.lp]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  refine le_trans ?_ hlog
  rw [show (N:ℝ)*(2*log (K112 q ℓ)) + 8*log (K112 q ℓ) =
    (2*(N:ℝ)+8)*log (K112 q ℓ) by ring]
  refine (mul_le_mul h₂ h₁ (log_nonneg H.k_ge112) (by positivity)).trans ?_
  unfold x
  field_simp
  norm_num

theorem k_growth112 (hn' : (N:ℝ) ≤ 129*ℓ) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤ 1 + tol q/8 := by
  refine (H.k_pow112 hn').trans (add_le_add le_rfl ((div_le_iff₀ H.qp).mpr ?_))
  linarith only [H.tiny112.2,sq_nonneg ℓ]

theorem block_price112 (hd : d ≤ D) (hn : 128*ℓ ≤ (N:ℝ)) (hn' : (N:ℝ) ≤ 129*ℓ)
    {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 24/(q:ℝ)) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤
      (1+tol q/2)*(1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2))) := by
  obtain ⟨ht,hu,_⟩ := H.tol_bounds
  have he := (H.avoid112 hd hn hp h).2
  refine (H.k_growth112 hn').trans ?_
  linarith only [he,ht,mul_le_mul_of_nonneg_right hu
    (exp_pos ((d:ℝ)*p - (N:ℝ)*((1-p)/2))).le]

theorem can_drop112 (hd : d ≤ D) (hd' : D ≤ d+4) (hn : 128*ℓ ≤ (N:ℝ))
    (hn' : (N:ℝ) ≤ 129*ℓ) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    CanDrop112 d N (K112 q ℓ) p := by
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  have hk := H.k_ge112
  have hk' : 0 ≤ K112 q ℓ := zero_le_one.trans hk
  have hw := (H.good_mass112 hg).trans (div_le_div_of_nonneg_right
    (show (3:ℝ) ≤ 24 by norm_num) H.qp.le)
  obtain ⟨h₀,h₁⟩ := H.avoid112 hd hn hp hw
  have ht := H.tol_bounds.2.1
  have hs : 1/2 ≤ 1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)) :=
    by linarith only [h₁,ht]
  have hc : (K112 q ℓ ^ 2)^N * K112 q ℓ ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : (8:ℕ) ≠ 0))
      (pow_nonneg (sq_nonneg _) N)).trans ?_
    linarith only [H.k_growth112 hn',ht]
  refine ⟨by linarith only [h₀],by linarith only [hs],?_⟩
  rw [mul_comm (K112 q ℓ),mul_assoc,mul_comm (K112 q ℓ)]
  refine (mul_le_mul (H.chance_miss112 hd' hp hg) hc (by positivity)
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hk))
  rw [K112,add_sub_cancel_left]
  have hq := H.qp
  field_simp
  linarith only [H.lp]

end WideScale

end PaperB.Overlap107

-- DropScale112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem WideScale.draw_number112 (H : WideScale D q ℓ r) :
    ∃ N : ℕ, 128*ℓ ≤ (N:ℝ) ∧ (N:ℝ) ≤ 129*ℓ := by
  refine ⟨⌈128*ℓ⌉₊,Nat.le_ceil _,?_⟩
  have hl : 0 ≤ 128*ℓ := by linarith only [H.lp]
  linarith only [Nat.ceil_lt_add_one hl,H.lp]

theorem WideScale.drop112 (H : WideScale D q ℓ r) (ht : Law t) (hd : d ≤ D) (hd' : D ≤ d+4)
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) : Drop112 d t I J (K112 q ℓ) := by
  obtain ⟨N,hn,hn'⟩ := H.draw_number112
  exact drop_induction112 ht H.k_ge112
    (fun i hi => H.can_drop112 hd hd' hn hn' ((lineRow_law ht).nn _) (hr i hi))
    (fun j hj => H.can_drop112 hd hd' hn hn' ((col_law111 ht).nn _) (hc j hj))

end PaperB.Overlap107

-- SmallScale111
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {I J : Finset (Fin q)} {t : Cell q → ℝ}

theorem WideScale.cell_upper111 (H : WideScale (d+2) q ℓ r) (ht : Law t) (he : largeCells t = ∅)
    (i j : Fin q) (hi : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (d:ℝ)*mix111 t u (i,j) ≤ ℓ/30 := by
  have hp : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hx : ((q:ℝ)-1)*t (i,j) ≤ 1/40 := by
    by_contra! h
    have hm : (i,j) ∈ largeCells t := mem_filter.mpr ⟨mem_univ _,h.le⟩
    simp [he] at hm
  have h₁ : ((q:ℝ)-1)*lineRow t i ≤ 2 := by
    linarith only [(abs_le.mp hi).2,H.tol_bounds.2.1]
  have h₂ : lineCol t j ≤ 1/80 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [(abs_le.mp hj).2,H.tol_bounds.2.1,H.many]
  have hy : ((q:ℝ)-1)*product111 t (i,j) ≤ 1/40 := by
    rw [product111,←mul_assoc]
    exact (mul_le_mul h₁ h₂ ((col_law111 ht).nn j) (by norm_num)).trans (by norm_num)
  have hz : ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/40 := by
    rw [mix_eq111]
    linarith only [mul_le_mul_of_nonneg_left hx hu.1,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu.2)]
  have hd : (d:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
    have heq := H.eqn
    push_cast at heq
    have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
    linarith only [heq,mul_le_mul_of_nonneg_right H.high H.qp.le,
      mul_le_mul_of_nonneg_left H.many hℓ,hℓ]
  refine (mul_le_mul_of_nonneg_right hd ((mix_law111 ht hu).nn _)).trans ?_
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ ℓ by linarith only [H.lp])]

end PaperB.Overlap107

-- SmallMain111
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {a : Cell q} {I J : Finset (Fin q)}

theorem SmallInput111.test_wide (V : SmallInput111 d a t I J ℓ)
    (H : WideScale (d+2) q ℓ r) (ht : Law t) (he : largeCells t = ∅) :
    SmallTest111 d a t I J (ℓ/100) (ℓ/30) 2 (tol q) (lineFactor111 q ℓ) (lineFactor111 q ℓ) := by
  have hf : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  obtain ⟨hτ,hτ',_⟩ := H.tol_bounds
  refine ⟨by linarith only [H.many],hτ,hτ',hf,hf,by norm_num,V.rows,V.cols,
    ?_,V.compare,V.start,?_,H.quadratic111⟩
  · intro u hu
    refine ⟨by positivity,by positivity,?_,?_,?_⟩
    · rw [row_mix111 ht]
      exact fun i hi => H.row_lower111 ((lineRow_law ht).nn i) (V.rowcut i hi)
    · rw [col_mix111 ht]
      exact fun j hj => H.row_lower111 ((col_law111 ht).nn j) (V.colcut j hj)
    exact fun i hi j hj => H.cell_upper111 ht he i j (V.rowcut i hi) (V.colcut j hj) hu
  have h₁ := H.initial_price111 hf hf le_rfl le_rfl
  rw [Nat.cast_succ,show (d:ℝ)+1+1 = (d:ℝ)+2 by ring] at h₁
  exact h₁.trans (by linarith only [hτ])

theorem Profile.small_source111_wide {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a)
    (H : WideScale (d+2) q ℓ r) (he : largeCells (tilted x Q a) = ∅)
    (V : SmallInput111 d a (tilted x Q a) I J ℓ) :
    PathInput111 (d+2) a (tilted x Q a) := by
  have ht : Law (tilted x Q a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  exact small_path111 D ha (V.test_wide H ht he)

end PaperB.Overlap107

-- MissingScale112
namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q D d : ℕ} {I : Finset (Fin q)} {p : Fin q → ℝ} {ℓ r : ℝ}

theorem WideScale.lip_price112 (H : WideScale D q ℓ r) (hd : d ≤ D) :
    2*d*((K112 q ℓ-1)*K112 q ℓ) ≤ lineFactor111 q ℓ * ((q:ℝ)-1) := by
  have hq := H.qp
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  have hK : K112 q ℓ ≤ 2 := by
    have ht := mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hq.le
    have hh : 128*ℓ/(q:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hq]
      linarith only [ht,H.tiny112.2,mul_le_mul_of_nonneg_right H.lp hl,sq_nonneg ℓ]
    rw [K112]
    linarith only [hh]
  have hu : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans
    (H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le))
  have hk : K112 q ℓ - 1 = 128*ℓ/(q:ℝ) := by rw [K112,add_sub_cancel_left]
  rw [hk]
  calc
    _ ≤ 2*(ℓ*q)*((128*ℓ/(q:ℝ))*2) := mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num))
      (mul_le_mul_of_nonneg_left hK (by positivity))
      (mul_nonneg (by positivity) (zero_le_one.trans H.k_ge112)) (by positivity)
    _ = 512*ℓ^2 := by field_simp;ring
    _ ≤ _ := by
      unfold lineFactor111
      rw [div_mul_eq_mul_div,le_div_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_left H.many (sq_nonneg ℓ),sq_nonneg ℓ]

theorem WideScale.singleton_diff_general112 (H : WideScale D q ℓ r) (hd : d ≤ D) (hd' : D ≤ d+4)
    (hp : Law p) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (i : Fin q) (hi : i ∈ I) (j : Fin q) (hj : j ∈ I) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      lineFactor111 q ℓ * |((q:ℝ)-1)*p i - ((q:ℝ)-1)*p j| := by
  have hdrop : Drop112 d (axis112 p) I ∅ (K112 q ℓ) :=
    H.drop112 (axis_law112 hp) hd hd' (by rw [axis_row112 hp];exact hg) (by simp)
  have hsmall (k) (hk : k ∈ I) : p k ≤ 1/2 :=
    (H.good_mass112 (hg k hk)).trans ((div_le_iff₀ H.qp).mpr (by linarith only [H.many]))
  have hl := singleton_lip112 hp H.k_ge112 (fun _ h => axis_drop112 hp hdrop h)
    (axis_steps112 hp I (Nat.le_succ d)) hi hj (hsmall i hi) (hsmall j hj)
  rw [←mul_sub,abs_mul,abs_of_nonneg (by linarith only [H.many] : 0 ≤ (q:ℝ)-1),←mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_right (H.lip_price112 hd) (abs_nonneg _))

theorem WideScale.singleton_diff112 (H : WideScale (d+1) q ℓ r)
    (hp : Law p) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (i : Fin q) (hi : i ∈ I) (j : Fin q) (hj : j ∈ I) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      lineFactor111 q ℓ * |((q:ℝ)-1)*p i - ((q:ℝ)-1)*p j| :=
  H.singleton_diff_general112 (Nat.le_succ d) (by omega) hp hg i hi j hj

end PaperB.Overlap107

-- Single112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1300000

variable {q d D : ℕ} {p : Fin q → ℝ} {I : Finset (Fin q)} {K ℓ r : ℝ}

theorem WideScale.drop_axis112 (H : WideScale D q ℓ r) (hp : Law p)
    (hd : d ≤ D) (hd' : D ≤ d+4) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) :
    Drop112 d (axis112 p) I ∅ (K112 q ℓ) :=
  H.drop112 (axis_law112 hp) hd hd' (by rw [axis_row112 hp]; exact hg) (by simp)

theorem WideScale.singleton_sharp112 (H : WideScale (d+1) q ℓ r) (hp : Law p)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) (hi : i ∈ I) :
    |singletonRatio111 d I p i| ≤ 128*ℓ/(q:ℝ) := by
  have hd := H.drop_axis112 hp (Nat.le_succ d) (by omega) hg
  exact (singleton_bound112 hp H.k_ge112 hd i hi).trans_eq
    (by rw [K112,add_sub_cancel_left])

theorem WideScale.singleton_small112 (H : WideScale (d+1) q ℓ r) (hp : Law p)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) (hi : i ∈ I) :
    |singletonRatio111 d I p i| ≤ lineFactor111 q ℓ := by
  refine (H.singleton_sharp112 hp hg i hi).trans (div_le_div_of_nonneg_right ?_ H.qp.le)
  linarith only [H.lp,le_self_pow₀ H.lp (by decide : (2:ℕ) ≠ 0)]

end PaperB.Overlap107

-- MissingControl112
namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q d : ℕ} {I J : Finset (Fin q)} {p : Fin q → ℝ} {ℓ r : ℝ}

theorem WideScale.ratio_control112 (H : WideScale (d+1) q ℓ r) (hp : Law p) {a : Fin q}
    (hsub : I ⊆ univ.erase a)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (hb : ∀ i ≠ a, i ∉ I → tol q ≤ |((q:ℝ)-1)*p i-1|) :
    RatioControl111 d p a I ((q:ℝ)-1) (tol q) (lineFactor111 q ℓ) (lineFactor111 q ℓ) :=
  ⟨hsub,fun i hi => (hg i hi).trans H.tol_bounds.2.1,hb,
    H.singleton_small112 hp hg,H.singleton_diff112 hp hg⟩

theorem WideScale.initial_slope112 (H : WideScale (d+1) q ℓ r) {t : Cell q → ℝ} (ht : Law t)
    {s : Cell q} (hs : ∀ b, 0 < t b → compat s b)
    (hi : I ⊆ univ.erase s.1) (hj : J ⊆ univ.erase s.2)
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hbr : ∀ i ≠ s.1, i ∉ I → tol q ≤ |((q:ℝ)-1)*lineRow t i-1|)
    (hbc : ∀ j ≠ s.2, j ∉ J → tol q ≤ |((q:ℝ)-1)*lineCol t j-1|) :
    |subsetSlope111 (d+1) I J t 0| ≤ tol q / 100 * Mzero s t := by
  have hf : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  exact initial_scale111_wide H ht hs hf hf le_rfl le_rfl
    (H.ratio_control112 (lineRow_law ht) hi hr hbr)
    (H.ratio_control112 (col_law111 ht) hj hc hbc)

end PaperB.Overlap107

-- BothStep111
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q d N : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

variable {ℓ r u : ℝ} {b : Cell q}

theorem WideScale.extra_room111 (H : WideScale d q ℓ r) :
    1+12/(q:ℝ) ≤ (1+tol q/3)*(1-exp (-10*ℓ)) := by
  have hp := H.qp
  have he : exp (-10*ℓ) ≤ 1/(q:ℝ) := by
    rw [←le_log_iff_exp_le (by positivity),log_div one_ne_zero hp.ne',log_one]
    linarith only [H.loghi,H.big]
  have h : 48/(q:ℝ) ≤ tol q := by
    unfold tol
    rw [←log_le_log_iff (by positivity) (by positivity),log_div (by norm_num) hp.ne',
      log_rpow hp]
    linarith only [H.big,H.loglo,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]
  have hc := mul_le_mul_of_nonneg_right H.tol_bounds.2.1 (exp_pos (-10*ℓ)).le
  rw [show 48/(q:ℝ) = 48*(1/(q:ℝ)) by ring] at h
  rw [show 12/(q:ℝ) = 12*(1/(q:ℝ)) by ring]
  linarith only [he,h,hc,show 0 < 1/(q:ℝ) by positivity]

theorem WideScale.pattern_extra111 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hN : 64*ℓ ≤ N) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
    (1+tol q/3)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
      covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) := by
  have hq : (12:ℝ) ≤ q := by linarith only [H.many]
  have h₁ := (pattern_good111 ht hu hb H.tol_bounds.2.1 hq d hI hJ).2
  have h₂ := H.rem_extra111 ht hu hb I J hN
  have hn := remCover_nn111 (mix_law111 ht hu) d I J b
  have he := exp_pos (base111 (d+1) t b + u*slope111 (d+1) t b)
  have h₃ : 0 ≤ 1+tol q/3 := by linarith only [H.tol_bounds.1]
  refine h₁.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H.extra_room111 he.le) hn) ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg h₃ he.le)]

theorem WideScale.pattern_sufficient111 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hN : 64*ℓ ≤ N)
    (hc : covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) ≤
      (1+tol q/3)*covChance111 (mix111 t u) (d+1) I J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
    (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
      covChance111 (mix111 t u) (d+1) I J := by
  have h := H.pattern_extra111 ht hu hb hI hJ hN
  have h₀ := H.tol_bounds.1.le
  have h₁ : (1+tol q/3)^2 ≤ 1+tol q := by
    linarith only [h₀,mul_le_mul_of_nonneg_left H.tol_bounds.2.1 h₀]
  let E := exp (base111 (d+1) t b + u*slope111 (d+1) t b)
  let C := covChance111 (mix111 t u) (d+1) I J
  have he : 0 ≤ E := (exp_pos _).le
  have hc' : 0 ≤ C := cov_nn111 (mix_law111 ht hu) _ _ _
  refine h.trans ?_
  calc
    _ ≤ (1+tol q/3)*E*((1+tol q/3)*C) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (1+tol q/3)^2*E*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ he) hc'

end PaperB.Overlap107

-- Iterate112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1400000

variable {q d N : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {K : ℝ}

private theorem sdiff_insert112 (I A : Finset (Fin q)) (i : Fin q) :
    I \ (insert i A) = (I \ A).erase i := by
  ext j
  simp only [mem_sdiff,mem_insert,mem_erase,not_or]
  tauto

variable {ℓ r u : ℝ} {b : Cell q}

theorem Drop112.pattern_wide (H : Drop112 d (mix111 t u) I J K)
    (S : WideScale (d+1) q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hk : 1 ≤ K) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4) (hN : 64*ℓ ≤ N)
    (hb : GoodCell t (tol q) b) (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
      (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
        covChance111 (mix111 t u) (d+1) I J :=
  S.pattern_sufficient111 ht hu hb hI hJ hN
    (H.more_erase (mix_law111 ht hu) hk hbudget b)

end PaperB.Overlap107

-- IterateBlock112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1500000

variable {q d n N : ℕ} {t : Cell q → ℝ} {A B : Finset (Fin q)}

variable {ℓ r m : ℝ}

namespace WideScale

variable (S : WideScale n q ℓ r)

include S

theorem required_mass112 (p : Fin q → ℝ) (hA : ∀ i ∈ A, |((q:ℝ)-1)*p i-1| ≤ tol q) :
    ∑ i ∈ A, p i ≤ A.card * (3/(q:ℝ)) := by
  have hp := S.qp
  have h₂ : (3:ℝ) ≤ q := by linarith only [S.many]
  have hv := S.tol_bounds.2.1
  have h (i : Fin q) (hi : i ∈ A) : p i ≤ 3/(q:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)-1 by linarith only [h₂])
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hA i hi)).2 hp.le,
      mul_le_mul_of_nonneg_left hv hp.le,h₂]
  exact (sum_le_sum (s:=A) (g:=fun _ => 3/(q:ℝ)) h).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem block_loss112 (ht : Law t) (hcount : A.card+B.card ≤ 8)
    (hA : ∀ i ∈ A, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hB : ∀ j ∈ B, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    1-blockMass111 t A B ≤ 24/(q:ℝ) := by
  have hw : (A.card:ℝ)+B.card ≤ 8 := by exact_mod_cast hcount
  have hp := S.required_mass112 _ hA
  have hp' := S.required_mass112 _ hB
  have hn : 0 ≤ ∑ i ∈ A, ∑ j ∈ B, t (i,j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ht.nn _
  unfold blockMass111
  linarith only [hp,hp',hn,mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ 3/(q:ℝ)),show 24/(q:ℝ) = 8*(3/q) by ring]

theorem delete_failure112 (hd : d ≤ n) (hN : 128*ℓ ≤ N)
    (hloss : 1-m ≤ 24/(q:ℝ)) :
    0 < m ∧ exp ((d:ℝ)*(1-m)-N*(m/2)) ≤ tol q/16 := by
  have hp := S.qp
  have hm : 3/4 ≤ m := by
    have h : 24/(q:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [S.many])
    linarith only [hloss,h]
  have hd' : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans (S.eqn.le.trans
    (mul_le_mul_of_nonneg_right S.high hp.le))
  have hdq : (d:ℝ)*(24/q) ≤ 24*ℓ := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [hd']
  have h : (d:ℝ)*(1-m)-N*(m/2) ≤ -24*ℓ := by
    linarith only [hdq,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]
  refine ⟨by linarith only [hm],(exp_le_exp.mpr h).trans ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right S.tol_bounds.2.2.2 (by norm_num : (0:ℝ) ≤ 16))
  rw [←le_log_iff_exp_le (by positivity),log_div (by positivity) (by norm_num),
    log_div one_ne_zero hp.ne',log_one]
  linarith only [S.loghi,S.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem delete_slack112 {a b e : ℝ} (hb : 0 ≤ b) (he : e ≤ tol q/16)
    (h : (1-e)*a ≤ (1+tol q/4)*b) : a ≤ (1+tol q/2)*b := by
  obtain ⟨hτ,hτ',_⟩ := S.tol_bounds
  have hp : 0 < 1-e := by linarith only [he,hτ']
  have hroom : 1+tol q/4 ≤ (1-e)*(1+tol q/2) := by
    linarith only [he,mul_le_mul_of_nonneg_right he hτ.le,
      mul_le_mul_of_nonneg_right hτ' hτ.le,hτ]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hroom hb)

end WideScale

end PaperB.Overlap107

-- IteratePair112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1500000

variable {q d n N : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

variable {K ℓ r : ℝ}

theorem Drop112.delete_general_wide (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : WideScale n q ℓ r) (hd : d ≤ n)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hloss : 1-blockMass111 t A B ≤ 24/(q:ℝ))
    {C D : Finset (Fin q)} (hcount : C.card+D.card ≤ 8) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ C) (J \ D) ≤
      (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨hz,he⟩ := S.delete_failure112 hd hN hloss
  have hmore := H.more_many ht hk hbudget hcount
  exact ⟨hz,S.delete_slack112 (cov_nn111 ht d I J) he
    ((block_extra111 ht hz (I \ C) (J \ D) d N).trans hmore)⟩

theorem Drop112.delete_many_wide (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : WideScale n q ℓ r) (hd : d ≤ n)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hcount : A.card+B.card ≤ 8)
    (hA : ∀ i ∈ A, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hB : ∀ j ∈ B, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) ≤
      (1+tol q/2)*covChance111 t d I J :=
  H.delete_general_wide ht hk S hd hN hbudget (S.block_loss112 ht hcount hA hB) hcount

theorem Drop112.delete_pair_sharp_wide (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : WideScale (d+2) q ℓ r) (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t (1+tol q/2) := by
  intro A B hA hB ha hb
  obtain ⟨hz,h⟩ := H.delete_many_wide ht hk S (by omega) hN hbudget
    (A:=A) (B:=B) (by omega) (fun i h => hi i (hA h)) (fun j h => hj j (hB h))
  have hn : 0 ≤ 1+tol q/2 := by linarith only [S.tol_bounds.1]
  exact ⟨hz,h.trans (mul_le_mul_of_nonneg_left
    (cov_steps111 ht I J (show d ≤ d+2 by omega)) hn)⟩

theorem Drop112.delete_pair_wide (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (S : WideScale (d+2) q ℓ r) (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t 2 := by
  intro A B hA hB ha hb
  obtain ⟨hz,h⟩ := H.delete_pair_sharp_wide ht hk S hN hbudget hi hj A B hA hB ha hb
  have hh : 1+tol q/2 ≤ 2 := by linarith only [S.tol_bounds.2.1]
  exact ⟨hz,h.trans (mul_le_mul_of_nonneg_right hh (cov_nn111 ht _ _ _))⟩

theorem WideScale.delete_pairs112 (S : WideScale (d+2) q ℓ r) (ht : Law t) (hk : 1 ≤ K)
    (hN : 128*ℓ ≤ N) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (drop : ∀ u ∈ Set.Icc (0:ℝ) 1, Drop112 d (mix111 t u) I J K) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) 2 := by
  intro u hu
  refine (drop u hu).delete_pair_wide (mix_law111 ht hu) hk S hN hbudget ?_ ?_
  · rw [row_mix111 ht]; exact hi
  rw [col_mix111 ht]
  exact hj

end PaperB.Overlap107

-- IterateScale112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1500000

variable {q d n : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

variable {ℓ r u : ℝ} {b : Cell q}

namespace WideScale

private theorem budget_iterate112 (S : WideScale n q ℓ r) :
    ∃ N : ℕ, 128*ℓ ≤ N ∧ ((K112 q ℓ)^2)^N * (K112 q ℓ)^8 ≤ 1+tol q/4 := by
  obtain ⟨N,h,h'⟩ := S.draw_number112
  exact ⟨N,h,by linarith only [S.k_growth112 h',S.tol_bounds.1]⟩

theorem delete_many112 (S : WideScale n q ℓ r) (ht : Law t) (hd : d ≤ n) (hd' : n ≤ d+4)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hA : A ⊆ I) (hB : B ⊆ J) (hcount : A.card+B.card ≤ 8) :
    0 < blockMass111 t A B ∧
    covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) ≤
      (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  exact (S.drop112 ht hd hd' hi hj).delete_many_wide ht S.k_ge112 S hd hN hK hcount
    (fun i h => hi i (hA h)) (fun j h => hj j (hB h))

theorem delete_pair112 (S : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    DeletePair111 d I J t 2 := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  exact (S.drop112 ht (show d ≤ d+2 by omega) (by omega) hi hj).delete_pair_wide
    ht S.k_ge112 S hN hK hi hj

theorem compare112 (S : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) 2 := by
  intro u hu
  refine S.delete_pair112 (mix_law111 ht hu) ?_ ?_
  · rw [row_mix111 ht]
    exact hi
  rw [col_mix111 ht]
  exact hj

theorem pattern112 (S : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
      (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
        covChance111 (mix111 t u) (d+1) I J := by
  obtain ⟨N,hN,hK⟩ := S.budget_iterate112
  have H : Drop112 d (mix111 t u) I J (K112 q ℓ) := by
    refine S.drop112 (mix_law111 ht hu) (by omega) (by omega) ?_ ?_
    · rw [row_mix111 ht]
      exact hi
    rw [col_mix111 ht]
    exact hj
  exact H.pattern_wide S ht hu S.k_ge112 hK (by linarith only [hN,S.lp]) hb hI hJ

end WideScale

end PaperB.Overlap107

-- Origin112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ}

theorem WideScale.ratios112 (H : WideScale (d+1) q ℓ r) {p : Fin q → ℝ} (hp : Law p) (i : Fin q) :
    RatioControl111 d p i (retained112 i p) ((q:ℝ)-1) (tol q)
      (lineFactor111 q ℓ) (lineFactor111 q ℓ) :=
  H.ratio_control112 hp (retained_sub112 i p) (retained_good112 i p) (retained_bad112 i p)

theorem WideScale.start112 (H : WideScale d q ℓ r) (ht : Law t)
    (hpos : 0 < chance (d:=d) (cover111 (retained112 a.1 (lineRow t))
      (retained112 a.2 (lineCol t))) (mix111 t 0)) :
    subsetRatio111 d (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t 0 ≤
      tol q/2 * Mzero a t := by
  let I := retained112 a.1 (lineRow t)
  let J := retained112 a.2 (lineCol t)
  have hd : 0 < d := by
    exact Nat.cast_pos.mp (show (0:ℝ) < d by linarith only [H.dp,H.qp])
  have hI := needs_row_bound112 ht I hd
  have hJ : chance (d:=d) (needs111 J) (lineCol t) ≤ Draw84.p d (max 1 J.card) :=
    needs_row_bound112 (transpose_law111 ht) J hd
  have h₁ := axis_nn112 (lineRow_law ht) d I
  have h₂ := axis_nn112 (col_law111 ht) d J
  rw [mix111_zero,cover_factor111] at hpos
  have h := mul_le_mul hI hJ h₂ (h₁.trans hI)
  have h₃ := log_le_log hpos h
  have hh := (hpos.trans_le h).ne'
  rw [log_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at h₃
  rw [subsetRatio111,mix111_zero,cover_factor111,log_pow]
  push_cast
  have hu := H.retain_deck112 (lineRow_law ht) a.1
  have hv := H.retain_deck112 (col_law111 ht) a.2
  unfold I J at h₃
  unfold Mzero
  unfold lineCost111 at hu hv
  linarith only [hu,hv,h₃]

end PaperB.Overlap107

-- Small112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q}

theorem Profile.small_two112_wide {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a) (H : WideScale (d+2) q ℓ r)
    (he : largeCells (tilted x Q a) = ∅) :
    PathInput111 (d+2) a (tilted x Q a) := by
  let t := tilted x Q a
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  refine D.small_source111_wide ha H he (I:=retained112 a.1 (lineRow t))
    (J:=retained112 a.2 (lineCol t)) ?_
  refine ⟨H.ratios112 (lineRow_law ht) a.1,H.ratios112 (col_law111 ht) a.2,
    hi,hj,H.compare112 ht hi hj,H.start112 ht ?_⟩
  exact D.cover_path_pos111 ha (retained_sub112 _ _) (retained_sub112 _ _)
    (Set.left_mem_Icc.mpr zero_le_one)

theorem Profile.small_path112_wide (D : Profile x P) (ha : 0 < cell x a) (H : WideScale d q ℓ r)
    (he : largeCells (tilted x P a) = ∅) :
    PathInput111 d a (tilted x P a) := by
  have hd : 2 ≤ d := by
    have h : (2:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact D.small_two112_wide ha H he

end PaperB.Overlap107

-- Light112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {a : Cell q}

theorem WideScale.heavy_price112 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 0 < covChance111 (mix111 t u) (d+1) I J) :
    (∑ b ∈ heavy112 I J t, term112 d I J t u b) ≤ (1+tol q)*
      (∑ b ∈ heavy112 I J t, exp (base111 (d+1) t b + u*slope111 (d+1) t b)*slope111 (d+1) t b) := by
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨_,hi,hj,hc'⟩ := mem_filter.mp hb
  have hs : 0 ≤ slope111 (d+1) t b := mul_nonneg (by positivity) hc'.le
  have h := H.pattern112 ht hr hc hu (heavy_good112 hr hc b hb) hi hj
  rw [term112,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

end PaperB.Overlap107

-- Main112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ}

theorem Profile.light_path112_wide {Q : Cell q → (Fin (d+1) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a) (H : WideScale (d+1) q ℓ r)
    (hl : LightBound112 d a (tilted x Q a)) :
    PathInput111 (d+1) a (tilted x Q a) := by
  let t := tilted x Q a
  let I := retained112 a.1 (lineRow t)
  let J := retained112 a.2 (lineCol t)
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  have hI := retained_sub112 a.1 (lineRow t)
  have hJ := retained_sub112 a.2 (lineCol t)
  have hp (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      0 < covChance111 (mix111 t u) (d+1) I J := D.cover_path_pos111 ha hI hJ hu
  apply D.of_subset111 ha
  refine ⟨I,J,hI,hJ,heavy112 I J t,heavy_good112 hi hj,?_⟩
  intro u hu
  have hc := Set.Ioo_subset_Icc_self hu
  have h₁ := H.heavy_price112 ht hi hj hc (hp u hc)
  have h₂ := H.start112 (a:=a) ht (hp 0 (Set.left_mem_Icc.mpr zero_le_one))
  rw [split_slope112 ht]
  unfold price111
  dsimp only [I,J,t] at *
  linarith only [h₁,h₂,hl u hu]

end PaperB.Overlap107

-- Fine112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {N n : ℕ} {ℓ r m K : ℝ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

namespace WideScale

variable (S : WideScale n q ℓ r)

include S

theorem delete_precise112 (hd : d ≤ n) (hN : 128*ℓ ≤ N)
    (hloss : 1-m ≤ 24/(q:ℝ)) :
    0 < m ∧ exp ((d:ℝ)*(1-m)-N*(m/2)) ≤ 1/(q:ℝ) := by
  have hp := S.qp
  have hm : 3/4 ≤ m := by
    have h : 24/(q:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [S.many])
    linarith only [hloss,h]
  have hd' : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans (S.eqn.le.trans
    (mul_le_mul_of_nonneg_right S.high hp.le))
  have hdq : (d:ℝ)*(24/q) ≤ 24*ℓ := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [hd']
  have h : (d:ℝ)*(1-m)-N*(m/2) ≤ -24*ℓ := by
    linarith only [hdq,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]
  refine ⟨by linarith only [hm],(exp_le_exp.mpr h).trans ?_⟩
  rw [←le_log_iff_exp_le (by positivity),log_div one_ne_zero hp.ne',log_one]
  linarith only [S.loghi,S.big]

theorem fine_bounds112 : 2/(q:ℝ) ≤ fine112 q ℓ ∧ fine112 q ℓ ≤ 1/2 := by
  have hq := S.qp
  unfold fine112
  constructor
  · exact div_le_div_of_nonneg_right (by nlinarith only [S.lp]) hq.le
  rw [div_le_iff₀ hq]
  linarith only [S.tiny112.2,mul_le_mul_of_nonneg_right S.tol_bounds.2.1 hq.le,sq_nonneg ℓ]

theorem refine_cost112 {a b e : ℝ} (hb : 0 ≤ b) (he : e ≤ 1/(q:ℝ))
    (h : (1-e)*a ≤ (1+fine112 q ℓ)*b) : a ≤ (1+2*fine112 q ℓ)*b := by
  obtain ⟨hf,hu⟩ := S.fine_bounds112
  rw [show (2:ℝ)/q = 2*(1/q) by ring] at hf
  have hf' : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hp : 0 < 1-e := by linarith only [he,hf,hu]
  have hroom : 1+fine112 q ℓ ≤ (1-e)*(1+2*fine112 q ℓ) := by
    linarith only [he,hf,mul_le_mul_of_nonneg_right he hf',
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/(q:ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hroom hb)

end WideScale

end PaperB.Overlap107

-- Upper112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.forward112 (S : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    remCover111 d I J t b ≤ (1+2*fine112 q ℓ)*covChance111 t (d+1) I J := by
  obtain ⟨N,hn,hn'⟩ := S.draw_number112
  have hcount : ({b.1} : Finset (Fin q)).card + ({b.2} : Finset (Fin q)).card ≤ 8 := by simp
  have he := S.block_loss112 ht hcount (by simpa using hi _ hI) (by simpa using hj _ hJ)
  obtain ⟨hz,hf⟩ := S.delete_precise112 (Nat.le_succ d) hn he
  have hmore := (S.drop112 ht (Nat.le_succ d) (by omega) hi hj).more_cost112 ht
    S.k_ge112 (S.k_pow112 hn') hcount
  have hc := S.refine_cost112 (cov_nn111 ht d I J) hf
    ((block_extra111 ht hz _ _ d N).trans hmore)
  rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase,(block_singleton111 t b).2] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (cov_steps111 ht I J (Nat.le_succ d))
    (by unfold fine112; positivity))

end PaperB.Overlap107

-- Rare112
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q d D : ℕ} {ℓ r p x : ℝ}

theorem WideScale.rare112 (H : WideScale D q ℓ r) (hd : d ≤ D) (hd' : D ≤ d+2)
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : 0 ≤ x) (hc : ((q:ℝ)-1)*x ≤ 1/20) :
    (1+tol q/2)*exp (-(d:ℝ)*(p-x)) ≤ (q:ℝ)^(-(4/5):ℝ) := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have ht := H.tol_bounds.1
  have ht' : tol q ≤ 1/1000 := by
    linarith only [H.tiny112.1,mul_le_mul_of_nonneg_right H.lp ht.le]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have hD : (D:ℝ) ≤ d+2 := by exact_mod_cast hd'
  have hm : r*((q:ℝ)-1) ≤ d := by linarith only [hD,H.eqn,H.low]
  have h₁ : 999/1000*r ≤ d*p := by
    linarith only [mul_le_mul_of_nonneg_right hm hp,
      mul_le_mul_of_nonneg_left (show 999/1000 ≤ ((q:ℝ)-1)*p by
        linarith only [ht',(abs_le.mp hg).1]) (by linarith only [H.low] : 0 ≤ r)]
  have h₂ : (d:ℝ)*x ≤ ℓ/15 := by
    have hv : (d:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
      linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,mul_le_mul_of_nonneg_right H.high hq.le,
        mul_le_mul_of_nonneg_left H.many hℓ.le,hℓ]
    linarith only [mul_le_mul_of_nonneg_right hv hx,mul_le_mul_of_nonneg_left hc hℓ.le]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_rpow hq]
  linarith only [h₁,h₂,H.loglo,H.loggap111,H.big,hr,
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num),
    log_le_sub_one_of_pos (show 0 < 1+tol q/2 by positivity),ht']

theorem WideScale.rare_sum112 (H : WideScale D q ℓ r) (hd : d ≤ D) :
    2*((d:ℝ)*3/q+1) * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : (d:ℝ)*3/q ≤ 3*ℓ := by
    rw [div_le_iff₀ hq]
    linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,
      mul_le_mul_of_nonneg_right H.high hq.le]
  refine (mul_le_mul_of_nonneg_right (show 2*((d:ℝ)*3/q+1) ≤ 8*ℓ by
    linarith only [h₁,H.lp]) (by positivity : 0 ≤ (q:ℝ)^(-(4/5):ℝ))).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hl.ne',log_rpow hq,log_rpow hq]
  linarith only [H.loglo,H.big,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]

end PaperB.Overlap107

-- AvoidLaw112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d D : ℕ} {ℓ r p : ℝ} {t s : Cell q → ℝ}
    {I J U V : Finset (Fin q)}

theorem WideScale.thinned112 (H : WideScale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (hs : Law s) (hp : 0 ≤ p) (hp' : p ≤ 24/(q:ℝ))
    (h : ∀ b, (1-p)*s b ≤ t b) :
    covChance111 s d U V ≤ (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨N,hn,hn'⟩ := H.draw_number112
  obtain ⟨hm,he⟩ := H.avoid112 hd hn hp hp'
  have hm₀ : 0 ≤ 1-p := by linarith only [hm]
  have hm₁ : 1-p ≤ 1 := sub_le_self _ hp
  have hk := H.k_ge112
  have hk' := zero_le_one.trans hk
  have hdrops := H.drop112 ht hd hd' hI hJ
  have hU' : I \ (I \ U) = U := by
    ext i
    simp only [mem_sdiff]
    have h₀ : i ∈ U → i ∈ I := @hU i
    tauto
  have hV' : J \ (J \ V) = V := by
    ext i
    simp only [mem_sdiff]
    have h₀ : i ∈ V → i ∈ J := @hV i
    tauto
  have hn₀ : (I \ U).card + (J \ V).card ≤ 8 := by
    rw [card_sdiff_of_subset hU,card_sdiff_of_subset hV]
    have hi := card_le_card hU
    have hj := card_le_card hV
    omega
  have hdelete := hdrops.drop_many ht hk (I \ U) (J \ V)
  rw [hU',hV'] at hdelete
  have hbudget := H.block_price112 hd hn hn' hp hp'
  have hstart := success_exp111 hm₁ d N
  rw [sub_sub_cancel] at hstart
  have hpos : 0 < 1-exp ((d:ℝ)*p-N*((1-p)/2)) := by
    linarith only [he,H.tol_bounds.2.1]
  apply le_of_mul_le_mul_left _ hpos
  refine (mul_le_mul_of_nonneg_right hstart (cov_nn111 hs _ _ _)).trans ?_
  refine (cov_extra111 ht hs hm₀ hm₁ h U V (d+N) d).trans ?_
  refine ((hdrops.sub hU hV).more ht hk' N).trans ?_
  refine (mul_le_mul_of_nonneg_left hdelete (by positivity)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (cov_nn111 ht _ _ _)
  rw [mul_comm _ (1+tol q/2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hn₀)
    (pow_nonneg (sq_nonneg _) N)).trans hbudget

end PaperB.Overlap107

-- Avoid112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J U V : Finset (Fin q)}

theorem WideScale.avoid_power112 (H : WideScale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : forbiddenMass112 t F ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*(1-forbiddenMass112 t F)^d * covChance111 t d I J := by
  have hx : forbiddenMass112 t F < 1 :=
    hp.trans_lt ((div_lt_iff₀ H.qp).mpr (by linarith only [H.many]))
  obtain ⟨hs,h⟩ := conditioned_law112 ht F hx
  have hb := H.thinned112 ht hd hd' hI hJ hU hV hc hs (forbidden_nn112 ht F) hp h
  rw [condition_chance112 F hx,mul_comm (1+tol q/2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr hx.le) _)

theorem WideScale.avoid_cells112 (H : WideScale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : forbiddenMass112 t F ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*exp (-(d:ℝ)*forbiddenMass112 t F)*covChance111 t D I J := by
  have hτ := H.tol_bounds.1
  have hx : forbiddenMass112 t F ≤ 1 :=
    hp.trans ((div_le_iff₀ H.qp).mpr (by linarith only [H.many]))
  have he : (1-forbiddenMass112 t F)^d ≤ exp (-(d:ℝ)*forbiddenMass112 t F) := by
    rw [neg_mul,←mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx)
      (by linarith only [add_one_le_exp (-forbiddenMass112 t F)]) d
  exact (H.avoid_power112 ht hd hd' hI hJ hU hV hc F hp).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
      (cov_steps111 ht I J hd) (cov_nn111 ht _ _ _) (by positivity))

theorem WideScale.arbitrary_forbidden112 (H : WideScale D q ℓ r) (ht : Law t)
    (hlo : D-4 ≤ d) (hhi : d ≤ D)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (F : Cell q → Prop) (hp : (∑ b, if F b then t b else 0) ≤ 24/(q:ℝ)) :
    chance (d:=d) (fun z => cover111 U V z ∧ ∀ i, ¬F (z i)) t ≤
      (1+tol q/2)*exp (-(d:ℝ)*(∑ b, if F b then t b else 0))*covChance111 t D I J :=
  H.avoid_cells112 ht hhi (by omega) hI hJ hU hV hc F hp

end PaperB.Overlap107

-- Loss112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem WideScale.loss112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} {p : ℝ} (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) (F : Cell q → Prop)
    (hm : (∑ b, if F b then t b else 0) = p - t (i,j)) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧ ∀ k, ¬ F (z k)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J := by
  have hmass : (∑ b, if F b then t b else 0) ≤ 24/(q:ℝ) := by
    rw [hm]
    exact ((sub_le_self _ (ht.nn _)).trans (H.good_mass112 hg)).trans
      (div_le_div_of_nonneg_right (by norm_num) H.qp.le)
  have hcard : I.card + J.card ≤ (I.erase i).card + (J.erase j).card + 8 := by
    have h₀ (x : Fin q) (S : Finset (Fin q)) : S.card ≤ (S.erase x).card + 1 := by
      by_cases hx : x ∈ S
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    have h₁ := h₀ i I
    have h₂ := h₀ j J
    omega
  have he := H.arbitrary_forbidden112 (d:=d) ht (by omega) (by omega)
    hI hJ (erase_subset i I) (erase_subset j J) hcard F hmass
  rw [hm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (H.rare112 (by omega) le_rfl hp hg (ht.nn _) hx)
    (cov_nn111 ht _ _ _))

theorem WideScale.loss_row112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} (hi : i ∈ I) (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧
      ∀ k, ¬ ((z k).1 = i ∧ (z k).2 ≠ j)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J :=
  H.loss112 ht hI hJ ((lineRow_law ht).nn i) (hI i hi) hx
    (fun b => b.1 = i ∧ b.2 ≠ j) (by
      refine Eq.trans ?_ (loss_mass_row112 t i j)
      refine sum_congr rfl fun b _ => ?_
      by_cases h : b.1 = i ∧ b.2 ≠ j <;> simp [h])

theorem WideScale.loss_col112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    {i j : Fin q} (hj : j ∈ J) (hx : ((q:ℝ)-1)*t (i,j) ≤ 1/20) :
    chance (d:=d) (fun z => cover111 (I.erase i) (J.erase j) z ∧
      ∀ k, ¬ ((z k).2 = j ∧ (z k).1 ≠ i)) t ≤
      (q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J :=
  H.loss112 ht hI hJ ((col_law111 ht).nn j) (hJ j hj) hx
    (fun b => b.2 = j ∧ b.1 ≠ i) (by
      refine Eq.trans ?_ (loss_mass_col112 t i j)
      refine sum_congr rfl fun b _ => ?_
      by_cases h : b.2 = j ∧ b.1 ≠ i <;> simp [h])

end PaperB.Overlap107

-- RareTotal112
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d D : ℕ} {ℓ r p x : ℝ}

theorem WideScale.rare_window112 (H : WideScale D q ℓ r) (hlo : D-2 ≤ d) (hhi : d ≤ D)
    (hp : 0 ≤ p) (hg : |((q:ℝ)-1)*p-1| ≤ tol q)
    (hx : 0 ≤ x) (hc : ((q:ℝ)-1)*x ≤ 1/20) :
    (1+tol q/2)*exp (-(d:ℝ)*(p-x)) ≤ (q:ℝ)^(-(4/5):ℝ) :=
  H.rare112 hhi (by omega) hp hg hx hc

theorem WideScale.rare_total112 (H : WideScale D q ℓ r) (hd : d ≤ D) :
    384*ℓ/q + 2*((d:ℝ)*3/q+1) * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h₁ : (d:ℝ)*3/q ≤ 3*ℓ := by
    rw [div_le_iff₀ hq]
    linarith only [show (d:ℝ) ≤ D by exact_mod_cast hd,H.eqn,
      mul_le_mul_of_nonneg_right H.high hq.le]
  have h₂ : (q:ℝ)⁻¹ ≤ (q:ℝ)^(-(4/5):ℝ) := by
    rw [←Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith only [H.many]) (by norm_num)
  have h₃ : 400*ℓ * (q:ℝ)^(-(4/5):ℝ) ≤ (q:ℝ)^(-(2/3):ℝ) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hl.ne',log_rpow hq,log_rpow hq]
    linarith only [H.loglo,H.big,H.loggap111,log_le_sub_one_of_pos (show (0:ℝ)<400 by norm_num)]
  rw [div_eq_mul_inv (384*ℓ)]
  refine le_trans ?_ h₃
  have h₄ : 384*ℓ+2*((d:ℝ)*3/q+1) ≤ 400*ℓ := by linarith only [h₁,H.lp]
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 384*ℓ),
    mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (q:ℝ)^(-(4/5):ℝ))]

end PaperB.Overlap107

-- CleanDirty112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)} {ℓ r : ℝ}

theorem WideScale.clean_extra112 (S : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    (1-384*ℓ/q)*covChance111 t (d+1) I J ≤ covChance111 t d I J := by
  have hdrop := S.drop112 ht (Nat.le_succ d) (by omega) hi hj
  have hx := hdrop.more ht (zero_le_one.trans S.k_ge112) 1
  rw [pow_one] at hx
  have hK : K112 q ℓ ≤ 2 := by
    rw [K112,show (2:ℝ) = 1+1 by norm_num]
    apply add_le_add le_rfl
    rw [div_le_iff₀ S.qp]
    linarith only [S.tiny112.2,mul_le_mul_of_nonneg_right S.tol_bounds.2.1 S.qp.le,
      S.lp,sq_nonneg (ℓ-1)]
  have h : (K112 q ℓ)^2 ≤ 1+384*ℓ/q := by
    have hx' := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr S.k_ge112)
    rw [show 384*ℓ/q = 3*(K112 q ℓ-1) by unfold K112;ring]
    linarith only [hx']
  have hp : 0 ≤ 384*ℓ/q := by
    have hℓ : 0 ≤ ℓ := by linarith only [S.lp]
    positivity
  linarith only [hx,mul_le_mul_of_nonneg_right h (cov_nn111 ht d I J),
    mul_le_mul_of_nonneg_left (cov_steps111 ht I J (Nat.le_succ d)) hp]

theorem WideScale.clean_reverse112 (S : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hz : 0 < blockMass111 t A B) :
    (1-384*ℓ/q)*covChance111 t (d+1) I J ≤
      covChance111 (blockLaw111 t A B) d (I \ A) (J \ B) +
        chance (d:=d) (dirty112 I J A B) t :=
  (S.clean_extra112 ht hi hj).trans (clean_dirty112 ht hz d I J)

end PaperB.Overlap107

-- Reverse112
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

variable {b : Cell q} {ℓ r : ℝ}

theorem WideScale.reverse112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, chance (d:=d+1) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).1 = i ∧ (z k).2 ≠ b.2)) ∧ (∃ k, z k = (i,b.2))) t ≤
      ((d:ℝ)+1)*t (i,b.2)*(q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J)
    (hc : ∀ j ∈ J.erase b.2, chance (d:=d+1) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).2 = j ∧ (z k).1 ≠ b.1)) ∧ (∃ k, z k = (b.1,j))) t ≤
      ((d:ℝ)+1)*t (b.1,j)*(q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b := by
  have h₁ := H.good_mass112 (hi _ hI)
  have h₂ := H.good_mass112 (hj _ hJ)
  have hm : 0 < blockMass111 t {b.1} {b.2} := by
    rw [(block_singleton111 _ _).1,bothMass111]
    have hp : 3/(q:ℝ) < 1/2 := (div_lt_iff₀ H.qp).mpr (by linarith only [H.many])
    linarith only [h₁,h₂,hp,ht.nn b]
  have he := H.clean_reverse112 ht hi hj hm
  rw [(block_singleton111 _ _).2,sdiff_singleton_eq_erase,sdiff_singleton_eq_erase] at he
  change (1-384*ℓ/q)*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b +
    chance (d:=d+1) (dirty112 I J {b.1} {b.2}) t at he
  have hs := (clean_split112 ht (d+1) I J b).trans
    (add_le_add (sum_le_sum hr) (sum_le_sum hc))
  have hR : ∑ i ∈ I.erase b.1, t (i,b.2) ≤ 3/(q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ht.nn _)).trans h₂
  have hC : ∑ j ∈ J.erase b.2, t (b.1,j) ≤ 3/(q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ht.nn _)).trans h₁
  simp only [←sum_mul,←mul_sum] at hs
  have hn := cov_nn111 ht (d+2) I J
  have hrare := H.rare_total112 (show d+1 ≤ d+2 by omega)
  rw [Nat.cast_succ] at hrare
  have hb : ((d:ℝ)+1)*(∑ i ∈ I.erase b.1, t (i,b.2)) +
      ((d:ℝ)+1)*(∑ j ∈ J.erase b.2, t (b.1,j)) ≤
      2*(((d:ℝ)+1)*3/q+1) := by
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ (d:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hC (show 0 ≤ (d:ℝ)+1 by positivity)]
  have hsum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (q:ℝ)^(-(4/5):ℝ) by positivity)) hn
  linarith only [he,hs,hsum,mul_le_mul_of_nonneg_right hrare hn]

end PaperB.Overlap107

-- RareMix112
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1400000

variable {q D : ℕ} {ℓ r u : ℝ} {t : Cell q → ℝ} {i j : Fin q}

theorem WideScale.rare_row112 (H : WideScale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (hc : (i,j) ∉ largeCells t)
    (hm : lineCol t j ≤ 1/50) :
    ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/20 := by
  refine rare_mix112 hu hc ?_
  have hr : ((q:ℝ)-1)*lineRow t i ≤ 2 := by
    linarith only [(abs_le.mp hg).2,H.tol_bounds.2.1]
  rw [product111,←mul_assoc]
  exact (mul_le_mul hr hm ((col_law111 ht).nn _) (by norm_num)).trans (by norm_num)

theorem WideScale.rare_col112 (H : WideScale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (hc : (i,j) ∉ largeCells t)
    (hm : lineRow t i ≤ 1/50) :
    ((q:ℝ)-1)*mix111 t u (i,j) ≤ 1/20 := by
  refine rare_mix112 hu hc ?_
  have hr : ((q:ℝ)-1)*lineCol t j ≤ 2 := by
    linarith only [(abs_le.mp hg).2,H.tol_bounds.2.1]
  rw [product111,mul_comm (lineRow t i),←mul_assoc]
  exact (mul_le_mul hr hm ((lineRow_law ht).nn _) (by norm_num)).trans (by norm_num)

theorem WideScale.rare_row_all112 (H : WideScale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (hc : ∀ j, (i,j) ∉ largeCells t)
    (hm : ∀ j, lineCol t j ≤ 1/50) :
    ∀ j, mix111 t u (i,j) ≤ 1/(20*((q:ℝ)-1)) := by
  intro j
  have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
  rw [le_div_iff₀ (by positivity)]
  linarith only [H.rare_row112 ht hu hg (hc j) (hm j)]

theorem WideScale.rare_col_all112 (H : WideScale D q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hg : |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (hc : ∀ i, (i,j) ∉ largeCells t)
    (hm : ∀ i, lineRow t i ≤ 1/50) :
    ∀ i, mix111 t u (i,j) ≤ 1/(20*((q:ℝ)-1)) := by
  intro i
  have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
  rw [le_div_iff₀ (by positivity)]
  linarith only [H.rare_col112 ht hu hg (hc i) (hm i)]

end PaperB.Overlap107

-- Back112
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.clean112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, ((q:ℝ)-1)*t (i,b.2) ≤ 1/20)
    (hc : ∀ j ∈ J.erase b.2, ((q:ℝ)-1)*t (b.1,j) ≤ 1/20) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b := by
  refine H.reverse112 ht hi hj hI hJ ?_ ?_
  · intro i h
    refine (witness112 ht I J (fun c => c.1 = i ∧ c.2 ≠ b.2) (i,b.2)).trans ?_
    rw [mul_assoc _ ((q:ℝ)^(-(4/5):ℝ))]
    exact mul_le_mul_of_nonneg_left (H.loss_row112 ht hi hj (mem_erase.mp h).2 (hr i h))
      (mul_nonneg (by positivity) (ht.nn _))
  intro j h
  refine (witness112 ht I J (fun c => c.2 = j ∧ c.1 ≠ b.1) (b.1,j)).trans ?_
  rw [mul_assoc _ ((q:ℝ)^(-(4/5):ℝ))]
  exact mul_le_mul_of_nonneg_left (H.loss_col112 ht hi hj (mem_erase.mp h).2 (hc j h))
    (mul_nonneg (by positivity) (ht.nn _))

theorem WideScale.compare_back112 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i ∈ I.erase b.1, (i,b.2) ∉ largeCells t)
    (hc : ∀ j ∈ J.erase b.2, (b.1,j) ∉ largeCells t) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 (mix111 t u) (d+2) I J ≤
      remCover111 (d+1) I J (mix111 t u) b := by
  have hl : 3/(q:ℝ) ≤ 1/50 := (div_le_iff₀ H.qp).mpr (by linarith only [H.many])
  refine H.clean112 (mix_law111 ht hu) (by rw [row_mix111 ht]; exact hi)
    (by rw [col_mix111 ht]; exact hj) hI hJ ?_ ?_
  · exact fun i h => H.rare_row112 ht hu (hi i (mem_erase.mp h).2) (hr i h)
      ((H.good_mass112 (hj _ hJ)).trans hl)
  exact fun j h => H.rare_col112 ht hu (hj j (mem_erase.mp h).2) (hc j h)
    ((H.good_mass112 (hi _ hI)).trans hl)

end PaperB.Overlap107

-- Sand113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.power113 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : |((q:ℝ)-1)*lineRow t b.1-1| ≤ tol q)
    (hj : |((q:ℝ)-1)*lineCol t b.2-1| ≤ tol q) :
    (1-fine112 q ℓ)*weight113 (d+1) t b ≤ bothMass111 t b ^ d ∧
    bothMass111 t b ^ d ≤ (1+fine112 q ℓ)*weight113 (d+1) t b := by
  have hq := H.qp
  have hm : 1-bothMass111 t b ≤ 6/(q:ℝ) := by
    rw [bothMass111]
    linarith only [H.good_mass112 hi,H.good_mass112 hj,ht.nn b,show 6/(q:ℝ) = 2*(3/q) by ring]
  have hh : 1/2 ≤ bothMass111 t b := by
    have h : 6/(q:ℝ) ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith only [H.many])
    linarith only [hm,h]
  have ht' := (both_mass_bounds111 ht b).2
  have hv := power_exp111 hh ht' d
  have hd : (d:ℝ)+1 ≤ ℓ*q := by
    have he := H.eqn
    rw [Nat.cast_succ] at he
    exact he.trans_le (mul_le_mul_of_nonneg_right H.high hq.le)
  have h₁ : 2*((d:ℝ)+1)*(1-bothMass111 t b)^2 ≤ fine112 q ℓ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      (pow_le_pow_left₀ (sub_nonneg.mpr ht') hm 2) (sq_nonneg _)
      (by have := H.lp; positivity)).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  have h₂ : 2*(1-bothMass111 t b) ≤ fine112 q ℓ := by
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  unfold weight113
  rw [Nat.cast_succ]
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ _) (exp_pos _).le).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂) (exp_pos _).le)⟩

end PaperB.Overlap107

-- Bounds113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.upper113 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) t ≤
      (1+4*fine112 q ℓ)*weight113 (d+1) t b * covChance111 t (d+1) I J := by
  have hp := (H.power113 (b:=b) ht (hi _ hI) (hj _ hJ)).2
  have hf := H.forward112 (b:=b) ht hi hj hI hJ
  have he : 0 ≤ weight113 (d+1) t b := (exp_pos _).le
  have hn : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hc : (1+fine112 q ℓ)*(1+2*fine112 q ℓ) ≤ 1+4*fine112 q ℓ := by
    linarith only [mul_le_mul_of_nonneg_right H.fine_bounds112.2 hn]
  rw [pattern_cond_all111 ht d hI hJ]
  refine (mul_le_mul hp hf (remCover_nn111 ht d I J b) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc he) (cov_nn111 ht _ _ _))
  ring

theorem WideScale.lower113 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, ((q:ℝ)-1)*t (i,b.2) ≤ 1/20)
    (hc : ∀ j ∈ J.erase b.2, ((q:ℝ)-1)*t (b.1,j) ≤ 1/20) :
    (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*weight113 (d+2) t b * covChance111 t (d+2) I J ≤
      chance (d:=d+1) (pattern111 I J {b.1} {b.2}) t := by
  have hp := (H.power113 (b:=b) ht (hi _ hI) (hj _ hJ)).1
  have hf := H.clean112 (b:=b) ht hi hj hI hJ hr hc
  have he : 0 ≤ weight113 (d+2) t b := (exp_pos _).le
  have hn : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hu : 0 ≤ 1-fine112 q ℓ := by linarith only [H.fine_bounds112.2]
  have hs : 1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ) ≤ (1-fine112 q ℓ)*(1-(q:ℝ)^(-(2/3):ℝ)) := by
    linarith only [mul_nonneg hn (show 0 ≤ (q:ℝ)^(-(2/3):ℝ) by positivity)]
  rw [pattern_cond_all111 ht (d+1) hI hJ]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs he)
    (cov_nn111 ht _ _ _)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hf (mul_nonneg hu he)).trans
    (mul_le_mul_of_nonneg_right hp (remCover_nn111 ht _ _ _ _)))
  ring

end PaperB.Overlap107

-- Charge113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem WideScale.onRow113_le (H : WideScale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q) (c : Cell q) :
    ∑ b, onRow113 t I b c ≤ 6/(q:ℝ) := by
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single c.1]
  · by_cases h : c.1 ∈ I
    · simp only [onRow113,h,and_self,ite_true]
      linarith only [row_abs113 ht c.1,H.good_mass112 (hi _ h),show 6/(q:ℝ) = 2*(3/q) by ring]
    simp [onRow113,h]; positivity
  · exact fun i _ h => by simp [onRow113,h]
  simp

theorem WideScale.onCol113_le (H : WideScale d q ℓ r) (ht : Law t)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) (c : Cell q) :
    ∑ b, onCol113 t J b c ≤ 6/(q:ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  rw [sum_eq_single c.2]
  · by_cases h : c.2 ∈ J
    · simp only [onCol113,h,and_self,ite_true]
      linarith only [col_abs113 ht c.2,H.good_mass112 (hj _ h),show 6/(q:ℝ) = 2*(3/q) by ring]
    simp [onCol113,h]; positivity
  · exact fun j _ h => by simp [onCol113,h]
  simp

theorem WideScale.flagged113_le (H : WideScale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) :
    ∑ b, flaggedCost113 I J t b ≤ ((largeCells t).card:ℝ) * (12/(q:ℝ)) := by
  refine (sum_le_sum (s:=univ) fun b _ => flagged_cover113 I J t b).trans ?_
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [sum_add_distrib]
  exact (add_le_add (H.onRow113_le ht hi c) (H.onCol113_le ht hj c)).trans_eq (by ring)

end PaperB.Overlap107

-- Sum113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.err_sum113 (H : WideScale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hne : largeCells t ≠ ∅) :
    ∑ b, errCell113 I J t b ≤
      tol q/q * ((largeCells t).card:ℝ) + √q * deltaSq t := by
  have hn : (1:ℝ) ≤ (largeCells t).card := by
    exact_mod_cast (show 1 ≤ (largeCells t).card from card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  have hτ := H.tol_bounds.1
  have hq := H.qp
  simp only [errCell113,sum_add_distrib,←mul_sum]
  refine add_le_add ?_ le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left (total_abs113 ht)
    (show 0 ≤ tol q/(8*q) by positivity))
    (mul_le_mul_of_nonneg_left (H.flagged113_le ht hi hj)
      (show 0 ≤ tol q/24 by positivity))).trans ?_
  field_simp
  linarith only [hn]

end PaperB.Overlap107

-- NegativeCost113
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {ℓ r p s : ℝ}

theorem WideScale.negative_cost113 (H : WideScale (d+2) q ℓ r)
    (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hi : |((q:ℝ)-1)*p-1| ≤ tol q) (hj : |((q:ℝ)-1)*s-1| ≤ tol q) :
    let n := ((d+2:ℕ):ℝ)
    let m := n * (exp (-n*p) * exp (-n*s))
    m ≤ tol q/24 ∧ m * (fine112 q ℓ + (q:ℝ)^(-(2/3):ℝ)) ≤ tol q/(8*q) ∧
      0 ≤ 1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ) := by
  let n := ((d+2:ℕ):ℝ)
  let m := n * (exp (-n*p) * exp (-n*s))
  change m ≤ _ ∧ m * _ ≤ _ ∧ _
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht := H.tol_bounds.1
  have hn' : log n ≤ log ℓ + log (q:ℝ) := by
    rw [←log_mul hl.ne' hq.ne']
    exact log_le_log hn (H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le))
  have h₀ : (d:ℝ) ≤ n := by unfold n; push_cast; linarith
  have he : log m ≤ -(9/10)*log (q:ℝ) := by
    unfold m
    rw [log_mul hn.ne' (by positivity),log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    linarith only [hl,hn',H.loggap111,H.loglo,H.row_lower111 hp hi,H.row_lower111 hs hj,
      mul_le_mul_of_nonneg_right h₀ hp,mul_le_mul_of_nonneg_right h₀ hs]
  have hu : m ≤ tol q/24 := by
    rw [←log_le_log_iff hm (by positivity),log_div ht.ne' (by norm_num),tol,log_rpow hq]
    linarith only [he,H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]
  have hf : m * fine112 q ℓ ≤ tol q/(16*q) := by
    rw [fine112,←log_le_log_iff (by positivity) (by positivity),
      log_mul hm.ne' (by positivity),log_div (by positivity) hq.ne',
      log_mul (by positivity : (10:ℝ)^5 ≠ 0) (by positivity),log_pow,log_pow,log_div ht.ne' (by positivity),
      log_mul (by norm_num) hq.ne',tol,log_rpow hq]
    push_cast
    linarith only [he,H.loglo,H.loggap111,H.big,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hr : m * (q:ℝ)^(-(2/3):ℝ) ≤ tol q/(16*q) := by
    rw [←log_le_log_iff (by positivity) (by positivity),
      log_mul hm.ne' (by positivity),log_rpow hq,log_div ht.ne' (by positivity),
      log_mul (by norm_num) hq.ne',tol,log_rpow hq]
    linarith only [he,H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have hz : (q:ℝ)^(-(2/3):ℝ) ≤ 1/2 := by
    rw [←log_le_log_iff (by positivity) (by norm_num),log_rpow hq,
      log_div one_ne_zero (by norm_num),log_one]
    linarith only [H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hu,?_,by linarith only [hz,H.fine_bounds112.2]⟩
  rw [mul_add]
  exact (add_le_add hf hr).trans_eq (by ring)

end PaperB.Overlap107

-- Negative113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1800000

variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

variable {ℓ r u : ℝ} {b : Cell q}

theorem WideScale.negative113 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 0 < covChance111 (mix111 t u) (d+2) I J)
    (hs : change111 t b ≤ 0) :
    term112 (d+1) I J t u b ≤ baseCell113 (d+2) I J t b +
      tol q/(8*q)*|change111 t b| +
        (if flagged113 t b then tol q/24*|change111 t b| else 0) := by
  let n := ((d+2:ℕ):ℝ)
  let v := exp (-n*lineRow t b.1) * exp (-n*lineCol t b.2)
  let x := change111 t b
  let P := chance (d:=d+1) (pattern111 I J {b.1} {b.2}) (mix111 t u)
  let C := covChance111 (mix111 t u) (d+2) I J
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnx : n*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn hs
  have hmx := mix_law111 ht hu
  have ht₀ := H.tol_bounds.1
  have hq := H.qp
  obtain ⟨hf,he,hz⟩ := H.negative_cost113 ((lineRow_law ht).nn _)
    ((col_law111 ht).nn _) (hi _ hI) (hj _ hJ)
  change n*v ≤ _ at hf
  change n*v*(fine112 q ℓ + (q:ℝ)^(-(2/3):ℝ)) ≤ _ at he
  rw [baseCell113,axis113,axis113,ite_eq_left hI,ite_eq_left hJ,abs_of_nonpos hs]
  change n*x*P/C ≤ n*x*v + tol q/(8*q)*(-x) + (if flagged113 t b then tol q/24*(-x) else 0)
  by_cases h : flagged113 t b
  · rw [ite_eq_left h]
    have hP : 0 ≤ P := by
      refine sum_nonneg fun _ _ => ?_
      exact ite_nonneg (prod_nonneg fun _ _ => hmx.nn _) le_rfl
    have hneg := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hnx hP) hp.le
    refine hneg.trans ?_
    have hδ : 0 ≤ tol q/(8*q)*(-x) := mul_nonneg (by positivity) (neg_nonneg.mpr hs)
    linarith only [hδ,mul_le_mul_of_nonneg_right hf (show 0 ≤ -x from neg_nonneg.mpr hs)]
  rw [ite_eq_right h,add_zero]
  have hl : 3/(q:ℝ) ≤ 1/50 := (div_le_iff₀ H.qp).mpr (by linarith only [H.many])
  have hm : (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*weight113 (d+2) (mix111 t u) b*C ≤ P := by
    refine H.lower113 hmx (by rw [row_mix111 ht]; exact hi)
      (by rw [col_mix111 ht]; exact hj) hI hJ ?_ ?_
    · exact fun i h' => H.rare_row112 ht hu (hi i (mem_erase.mp h').2)
        (fun hc => h (Or.inl ⟨i,hc⟩)) ((H.good_mass112 (hj _ hJ)).trans hl)
    exact fun j h' => H.rare_col112 ht hu (hj j (mem_erase.mp h').2)
      (fun hc => h (Or.inr ⟨j,hc⟩)) ((H.good_mass112 (hi _ hI)).trans hl)
  have hv : v ≤ weight113 (d+2) (mix111 t u) b := by
    unfold v
    rw [←exp_add,weight113,bothMass111,row_mix111 ht,col_mix111 ht]
    apply exp_le_exp.mpr
    change -n*lineRow t b.1 + -n*lineCol t b.2 ≤ n*_
    linarith only [mul_nonneg hn (hmx.nn b)]
  have hu' : (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*v*C ≤ P :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hz) hp.le).trans hm
  have hbound : n*x*P/C ≤ n*x*((1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*v) := by
    rw [div_le_iff₀ hp,mul_assoc (n*x)]
    exact mul_le_mul_of_nonpos_left hu' hnx
  exact hbound.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ -x from neg_nonneg.mpr hs)])

end PaperB.Overlap107

-- PositiveScale113
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q D : ℕ} {ℓ r a c m : ℝ}

namespace WideScale

variable (H : WideScale D q ℓ r)

include H

private theorem positive_line113 (ha : 0 ≤ a) (hi : |((q:ℝ)-1)*a-1| ≤ tol q) :
    r-1 ≤ (D:ℝ)*a := by
  rw [H.eqn]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).1
    (show 0 ≤ r by linarith only [H.low]),mul_nonneg (show 0 ≤ r by linarith only [H.low]) ha,
    H.tiny112.1,mul_le_mul_of_nonneg_right H.high H.tol_bounds.1.le]

theorem positive_square113 (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q)
    (hm : 0 ≤ m) (hs : ((q:ℝ)-1)*m ≤ 1/40) :
    (D:ℝ)^2 * (exp (-(D:ℝ)*a) * exp (-(D:ℝ)*c)) * exp ((D:ℝ)*m) ≤ √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hd : 0 < (D:ℝ) := by linarith only [H.dp,H.qp]
  have hdq : (D:ℝ) ≤ ℓ*q := H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le)
  have hsm : (D:ℝ)*m ≤ ℓ/30 := by
    have hv : (D:ℝ) ≤ (4*ℓ/3)*((q:ℝ)-1) := by
      linarith only [hdq,mul_le_mul_of_nonneg_left H.many hℓ.le,hℓ]
    linarith only [mul_le_mul_of_nonneg_right hv hm,mul_le_mul_of_nonneg_left hs hℓ.le]
  have hr := log_le_log (mul_pos hq (exp_pos _)) H.upper
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hℓ.ne'] at hr
  have hd' := log_le_log hd hdq
  rw [log_mul hℓ.ne' hq.ne'] at hd'
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_exp,log_exp,log_sqrt hq.le]
  push_cast
  linarith only [H.positive_line113 ha hi,H.positive_line113 hc hj,hsm,hr,hd',
    H.loggap111,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem positive_charge113 (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q) :
    4*fine112 q ℓ + (D:ℝ)*(a*c) ≤ tol q / √q := by
  have hq := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hdq : (D:ℝ) ≤ ℓ*q := H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le)
  have hp : (D:ℝ)*(a*c) ≤ ℓ*q*((3/(q:ℝ))*(3/q)) :=
    mul_le_mul hdq (mul_le_mul (H.good_mass112 hi) (H.good_mass112 hj) hc (by positivity))
      (mul_nonneg ha hc) (by positivity)
  refine le_trans (b := 10^6 * ℓ^2/(q:ℝ)) ?_ ?_
  · refine (add_le_add le_rfl hp).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  have ht := H.tol_bounds.1
  rw [←log_le_log_iff (by positivity) (by positivity),log_div (by positivity) hq.ne',
    log_div ht.ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,
    log_sqrt hq.le,tol,log_rpow hq]
  push_cast
  linarith only [H.loggap111,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end WideScale

end PaperB.Overlap107

-- PositiveCost113
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q D : ℕ} {ℓ r a c m δ : ℝ}

theorem WideScale.positive_cost113 (H : WideScale D q ℓ r) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hi : |((q:ℝ)-1)*a-1| ≤ tol q) (hj : |((q:ℝ)-1)*c-1| ≤ tol q)
    (hm : 0 ≤ m) (hs : ((q:ℝ)-1)*m ≤ 1/40)
    (hδ : 0 ≤ δ) (hm' : m ≤ a*c+δ) :
    (D:ℝ)*δ*((1+4*fine112 q ℓ)*exp ((D:ℝ)*(1-a-c+m-1))) ≤
    (D:ℝ)*δ*(exp (-(D:ℝ)*a)*exp (-(D:ℝ)*c)) + tol q/(8*q)*δ + √q*δ^2 := by
  have hq := H.qp
  have hD : 0 < (D:ℝ) := by linarith only [H.dp,H.qp]
  have ht := H.tol_bounds.1
  let A := exp (-(D:ℝ)*a) * exp (-(D:ℝ)*c)
  let y := (D:ℝ)*m
  let F := 4*fine112 q ℓ + (D:ℝ)*(a*c)
  have hA : 0 < A := by unfold A; positivity
  have hF : 0 ≤ F := by unfold F fine112; positivity
  have hsq : (D:ℝ)^2*A*exp y ≤ √q := H.positive_square113 ha hc hi hj hm hs
  have hlin : (D:ℝ)*A*exp y*F ≤ tol q/(8*q) := by
    have h₁ : (D:ℝ)^2*A*exp y*F ≤ tol q :=
      (mul_le_mul hsq (H.positive_charge113 ha hc hi hj) hF (by positivity)).trans_eq
       (by field_simp)
    apply le_of_mul_le_mul_left _ hD
    refine le_trans (b := tol q) (by linarith only [h₁]) ?_
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right H.dp ht.le,mul_nonneg hq.le ht.le]
  have hstep : (1+4*fine112 q ℓ)*exp y ≤ 1+(F+(D:ℝ)*δ)*exp y := by
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h₁
    have h₂ : y ≤ (D:ℝ)*(a*c+δ) := mul_le_mul_of_nonneg_left hm' hD.le
    unfold F
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (exp_pos y).le]
  have hid : exp ((D:ℝ)*(1-a-c+m-1)) = A*exp y := by
    unfold A y
    rw [←exp_add,←exp_add]
    congr 1
    ring
  rw [hid]
  calc
    _ = ((D:ℝ)*δ*A)*((1+4*fine112 q ℓ)*exp y) := by ring
    _ ≤ ((D:ℝ)*δ*A)*(1+(F+(D:ℝ)*δ)*exp y) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (D:ℝ)*δ*A + ((D:ℝ)*A*exp y*F)*δ + ((D:ℝ)^2*A*exp y)*δ^2 := by ring
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlin hδ))
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

end PaperB.Overlap107

-- Positive113
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q d : ℕ} {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem WideScale.positive113 (H : WideScale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < covChance111 (mix111 t u) (d+1) I J)
    (hb : b ∉ largeCells t) (hs : 0 < change111 t b) :
    term112 d I J t u b ≤ baseCell113 (d+1) I J t b +
      tol q/(8*q)*|change111 t b| + √q * (change111 t b)^2 := by
  have ht' := mix_law111 ht hu
  have htop := H.upper113 (b:=b) ht' (by rw [row_mix111 ht]; exact hi)
    (by rw [col_mix111 ht]; exact hj) hI hJ
  have hm : mix111 t u b ≤ lineRow t b.1*lineCol t b.2+change111 t b :=
    add_le_add le_rfl (mul_le_of_le_one_left hs.le hu.2)
  have hsmall : ((q:ℝ)-1)*mix111 t u b ≤ 1/40 := by
    have hentry : ((q:ℝ)-1)*t b ≤ 1/40 :=
      le_of_not_ge fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hmt : mix111 t u b ≤ t b := by
      unfold change111 product111 at hm
      linarith only [hm]
    exact (mul_le_mul_of_nonneg_left hmt (by linarith only [H.many])).trans hentry
  have hcost := H.positive_cost113 ((lineRow_law ht).nn _) ((col_law111 ht).nn _)
    (hi _ hI) (hj _ hJ) (ht'.nn b) hsmall hs.le hm
  have hid : slope111 (d+1) t b = ((d+1:ℕ):ℝ)*change111 t b := rfl
  have hn : 0 ≤ slope111 (d+1) t b := hid.ge.trans' (mul_nonneg (by positivity) hs.le)
  rw [term112,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left htop hn).trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [weight113,bothMass111,row_mix111 ht,col_mix111 ht,baseCell113,
    axis113,ite_eq_left hI,axis113,ite_eq_left hJ,hid,abs_of_pos hs]
  exact hcost

end PaperB.Overlap107

-- BaselineAxis113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

variable {q D : ℕ} {ℓ r : ℝ}

theorem WideScale.axis_upper113 (H : WideScale D q ℓ r) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) : exp (-(D:ℝ)*p) ≤ 8*ℓ/q := by
  have hr : 0 ≤ r := by linarith only [H.low]
  have h₀ : -1/2 ≤ (D:ℝ)*p-r := by
    rw [H.eqn]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hr,mul_nonneg hr hp,
      H.tiny112.1,mul_le_mul_of_nonneg_right H.high H.tol_bounds.1.le]
  have h₁ : 1/2 ≤ exp ((D:ℝ)*p-r) :=
    by linarith only [h₀,add_one_le_exp ((D:ℝ)*p-r)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (-(D:ℝ)*p)).le
  rw [←exp_add,show -(D:ℝ)*p+((D:ℝ)*p-r) = -r by ring] at h₂
  apply (le_div_iff₀ H.qp).mpr
  linarith only [H.upper,mul_le_mul_of_nonneg_right h₂ H.qp.le]

theorem WideScale.axis_bound113 (H : WideScale D q ℓ r) {p : Fin q → ℝ} (hp : Law p)
    {I : Finset (Fin q)} (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) :
    0 ≤ axis113 D I p i ∧ axis113 D I p i ≤ 8*ℓ/q := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  unfold axis113
  split
  · next hi => exact ⟨(exp_pos _).le,H.axis_upper113 (hp.nn i) (hg i hi)⟩
  exact ⟨le_rfl,by positivity⟩

private theorem exp_delta113 {x y B : ℝ} (hx : exp x ≤ B) (hy : exp y ≤ B) :
    |exp x - exp y| ≤ B*|x-y| := by
  have h (a b : ℝ) (ha : exp a ≤ B) : exp a-exp b ≤ B*|a-b| := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [←exp_add,add_sub_cancel] at he
    linarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (exp_pos a).le,
      mul_le_mul_of_nonneg_right ha (abs_nonneg (a-b))]
  exact abs_le.mpr ⟨by linarith only [h y x hy,congrArg (B * ·) (abs_sub_comm x y)],h x y hx⟩

theorem WideScale.axis_lip113 (H : WideScale D q ℓ r) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    |exp (-(D:ℝ)*p)-exp (-(D:ℝ)/((q:ℝ)-1))| ≤ lineFactor111 q ℓ * |((q:ℝ)-1)*p-1| := by
  have hq := H.qp
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hl : 0 < ℓ := by linarith only [H.lp]
  have hu : exp (-(D:ℝ)/((q:ℝ)-1)) ≤ 8*ℓ/q := by
    rw [←mul_one_div]
    apply H.axis_upper113 (by positivity)
    rw [mul_div_cancel₀ _ hQ.ne',sub_self,abs_zero]
    exact H.tol_bounds.1.le
  have hd : (D:ℝ)/((q:ℝ)-1) ≤ 2*ℓ := by
    rw [div_le_iff₀ hQ,H.eqn]
    linarith only [mul_le_mul_of_nonneg_right H.high hq.le,mul_le_mul_of_nonneg_left H.many hl.le,hl]
  have h := exp_delta113 (H.axis_upper113 hp hg) hu
  rw [show -(D:ℝ)*p - -(D:ℝ)/((q:ℝ)-1) =
      -((D:ℝ)/((q:ℝ)-1))*(((q:ℝ)-1)*p-1) by field_simp; ring,
    abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (D:ℝ)/((q:ℝ)-1) by positivity),←mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*ℓ/(q:ℝ) by positivity)).trans ?_
  unfold lineFactor111
  field_simp
  norm_num

end PaperB.Overlap107

-- Baseline113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1700000

variable {q D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ}

theorem WideScale.axis_err113 (H : WideScale D q ℓ r) {p : Fin q → ℝ}
    (hp : Law p) (a : Fin q) (ha : p a = 0) :
    err111 p (axis113 D (retained112 a p) p) (exp (-(D:ℝ)/((q:ℝ)-1))) ≤
      ((72*(lineFactor111 q ℓ)^2 + 36*(lineFactor111 q ℓ)^2/(tol q)^2)/((q:ℝ)-1)) *
        lineCost111 ((q:ℝ)-1) a p := by
  let I := retained112 a p
  let v := exp (-(D:ℝ)/((q:ℝ)-1))
  let L := lineFactor111 q ℓ
  have hQ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hL : v ≤ L := by
    unfold v L lineFactor111
    rw [←mul_one_div]
    refine (H.axis_upper113 (by positivity) ?_).trans
      (div_le_div_of_nonneg_right ?_ H.qp.le)
    · rw [mul_div_cancel₀ _ hQ.ne',sub_self,abs_zero]
      exact H.tol_bounds.1.le
    linarith only [H.lp,le_self_pow₀ H.lp (by decide : (2:ℕ) ≠ 0)]
  have h₁ := good_mass111 hp a hQ (retained_sub112 a p)
    (fun i hi => (retained_good112 a p i hi).trans H.tol_bounds.2.1)
  have h₂ := bad_mass111 hp ha hQ H.tol_bounds.1 H.tol_bounds.2.1 (retained_bad112 a p)
  have hgood : ∑ i ∈ I, p i*(axis113 D I p i-v)^2 ≤
      L^2 * (18/((q:ℝ)-1)*lineCost111 ((q:ℝ)-1) a p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg L))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (H.axis_lip113 (hp.nn i) (retained_good112 a p i hi)) 2
    rw [sq_abs,mul_pow,sq_abs] at h
    rw [axis113,ite_eq_left hi,mul_left_comm (L^2)]
    exact mul_le_mul_of_nonneg_left h (hp.nn _)
  have hbad : ∑ i ∈ Iᶜ, p i*(axis113 D I p i-v)^2 ≤
      (36/(tol q)^2/((q:ℝ)-1)*lineCost111 ((q:ℝ)-1) a p) * L^2 := by
    have hs (i) (hi : i ∈ Iᶜ) : p i*(axis113 D I p i-v)^2 = p i*v^2 := by
      rw [axis113,ite_eq_right (mem_compl.mp hi),zero_sub,neg_sq]
    rw [sum_congr rfl hs,←sum_mul]
    exact mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le hL 2)
      (sq_nonneg _) ((sum_nonneg fun i _ => hp.nn i).trans h₂)
  have hm : 0 ≤ lineCost111 ((q:ℝ)-1) a p := sum_nonneg fun _ _ => sq_nonneg _
  rw [err111,←sum_add_sum_compl I]
  refine (add_le_add hgood hbad).trans ?_
  calc
    _ = ((18*L^2 + 36*L^2/(tol q)^2)/((q:ℝ)-1)) * lineCost111 ((q:ℝ)-1) a p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)) le_rfl) hQ.le) hm

theorem WideScale.baseline_abs113 (H : WideScale D q ℓ r) (ht : Law t) (a : Cell q)
    (hs : ∀ b, 0 < t b → compat a b) :
    |∑ b, baseCell113 D (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t b|
      ≤ tol q/100 * Mzero a t := by
  have hr : lineRow t a.1 = 0 :=
    sum_eq_zero fun j _ => (ht.nn (a.1,j)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).1 rfl).elim
  have hc : lineCol t a.2 = 0 :=
    sum_eq_zero fun i _ => (ht.nn (i,a.2)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).2 rfl).elim
  have h₁ := H.axis_err113 (lineRow_law ht) a.1 hr
  have h₂ := H.axis_err113 (col_law111 ht) a.2 hc
  have h := add_le_add h₁ h₂
  rw [←mul_add] at h
  have hL : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  have hD : 0 < D := Nat.cast_pos.mp (show 0 < (D:ℝ) by linarith only [H.dp,H.qp])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  have hb := H.initial_price111 hL hL le_rfl le_rfl
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  rw [baseline_cov113,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hd := (abs_cov111 ht _ _ _ _).trans h
  rw [Nat.cast_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hm)
  rw [mul_assoc]
  exact (le_of_eq (show ((n:ℝ)+1) * _ = ((n:ℝ)+1)/2 * (2 * _) by ring)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

theorem WideScale.baseline113 (H : WideScale D q ℓ r) (ht : Law t) (a : Cell q)
    (hs : ∀ b, 0 < t b → compat a b) :
    (∑ b, baseCell113 D (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t b)
      ≤ tol q/2 * Mzero a t := by
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_abs_self _).trans ((H.baseline_abs113 ht a hs).trans
    (mul_le_mul_of_nonneg_right (by linarith only [H.tol_bounds.1]) hm))

end PaperB.Overlap107

-- Collect113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {a : Cell q}

theorem WideScale.collect113 (H : WideScale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hne : largeCells t ≠ ∅)
    (hbase : (∑ b, baseCell113 (d+2) I J t b) ≤ tol q/2 * Mzero a t)
    (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hprob : 0 < covChance111 (mix111 t u) (d+2) I J) :
    (∑ b ∈ (heavy112 I J t)ᶜ, term112 (d+1) I J t u b) ≤
      tol q/q * ((largeCells t).card:ℝ) + tol q/2 * Mzero a t + √q * deltaSq t := by
  have hb : (∑ b ∈ (heavy112 I J t)ᶜ, baseCell113 (d+2) I J t b) ≤ tol q/2 * Mzero a t := by
    rw [←sum_compl_add_sum (heavy112 I J t)] at hbase
    exact (le_add_of_nonneg_right
      (sum_nonneg fun _ h => heavy_base113 _ h)).trans hbase
  have he := (sum_le_sum_of_subset_of_nonneg (subset_univ (heavy112 I J t)ᶜ)
    (fun b _ _ => errCell_nn113 I J t b)).trans (H.err_sum113 ht hi hj hne)
  refine le_trans ?_ ((add_le_add hb he).trans_eq (by ring))
  rw [←sum_add_distrib]
  refine sum_le_sum fun b h => ?_
  by_cases hreq : b.1 ∈ I ∧ b.2 ∈ J
  · rcases lt_or_ge 0 (change111 t b) with hp|hn
    · have hx : b ∉ largeCells t :=
        fun hl => mem_compl.mp h (mem_filter.mpr ⟨hl,hreq.1,hreq.2,hp⟩)
      refine (H.positive113 ht hi hj hreq.1 hreq.2 hu hprob hx hp).trans ?_
      have hf : 0 ≤ flaggedCost113 I J t b := ite_nonneg (abs_nonneg _) le_rfl
      have hτ := H.tol_bounds.1
      unfold errCell113
      linarith only [mul_nonneg (show 0 ≤ tol q/24 by positivity) hf]
    refine (H.negative113 ht hi hj hreq.1 hreq.2 hu hprob hn).trans ?_
    simp only [errCell113,flaggedCost113,hreq.1,hreq.2,true_and,mul_ite,mul_zero]
    linarith only [mul_nonneg (sqrt_nonneg (q:ℝ)) (sq_nonneg (change111 t b))]
  obtain ⟨h₁,h₂⟩ := outside113 (t:=t) (d+1) u hreq
  rw [h₁,h₂,zero_add]
  exact errCell_nn113 _ _ _ _

end PaperB.Overlap107

-- Large113
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q}

theorem Profile.large113_wide {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (H : WideScale (d+2) q ℓ r) (ha : 0 < cell x a)
    (hne : largeCells (tilted x Q a) ≠ ∅) :
    LightBound112 (d+1) a (tilted x Q a) := by
  let t := tilted x Q a
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  intro u hu
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  have hI := retained_sub112 a.1 (lineRow t)
  have hJ := retained_sub112 a.2 (lineCol t)
  have hc := Set.Ioo_subset_Icc_self hu
  exact H.collect113 ht hi hj hne (H.baseline113 ht a (tilt_compat111 x Q a)) hc
    (D.cover_path_pos111 ha hI hJ hc)

theorem Profile.path113_wide (D : Profile x P) (H : WideScale d q ℓ r) (ha : 0 < cell x a) :
    PathInput111 d a (tilted x P a) := by
  by_cases he : largeCells (tilted x P a) = ∅
  · exact D.small_path112_wide ha H he
  have hd : 2 ≤ d := by
    have h : (2:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact D.light_path112_wide ha H (D.large113_wide H ha he)

theorem WideScale.covers113 (H : WideScale d q ℓ r) : Covers d q :=
  covers111 fun D _ _ ha _ => D.path113_wide H ha

end PaperB.Overlap107

#print axioms PaperB.Overlap107.WideScale.covers113
