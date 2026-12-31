module
public import JSUpperRate

@[expose] public section
noncomputable section
-- ThetaSmall116
open scoped Classical

namespace PaperB.Overlap107

open Real Draw84

set_option maxHeartbeats 1200000

variable {d Q q : ℕ} {ℓ r : ℝ}

theorem WideScale.theta116_small (H : WideScale d q ℓ r) :
    (d:ℝ)*|theta116 d (q-1)| ≤ 36*ℓ^2/q ∧ 36*ℓ^2/q ≤ 3/100 := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have h₁ : 12*ℓ^2/q ≤ 1/100 :=
    H.tiny_uniform112.trans (div_le_div_of_nonneg_right
      (pow_le_one₀ H.tol_bounds.1.le H.tol_bounds.2.1) (by norm_num))
  have ht := H.small_uniform112 (by omega : 2 ≤ q-1) (Nat.sub_le q 1)
  rw [show 36*ℓ^2/q = 3*(12*ℓ^2/q) by ring]
  refine ⟨?_,by linarith only [h₁]⟩
  exact (theta_bound116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
    (ht.trans (by linarith only [h₁]))).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

end PaperB.Overlap107

-- RootBound116
open scoped Classical

namespace PaperB.Overlap107

open Real

set_option maxHeartbeats 1300000

variable {d q : ℕ} {ℓ r u : ℝ}

theorem WideScale.square116 (H : WideScale d q ℓ r)
    (hu : u ^ 2 ≤ ((1+|theta116 d (q-1)|) / ((q:ℝ)-1))*u + |theta116 d (q-1)|) :
    (d:ℝ)*(|theta116 d (q-1)|+u^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  let t := |theta116 d (q-1)|
  obtain ⟨h₁,h₂⟩ := H.theta116_small
  have h₃ : t ≤ 1 := by
    have hd : 1 ≤ (d:ℝ) := by linarith only [H.many,H.dp]
    have h := le_mul_of_one_le_left (abs_nonneg (theta116 d (q-1))) hd
    unfold t
    linarith only [h,h₁,h₂]
  let a := (1+t)/((q:ℝ)-1)
  have hp := H.qp
  have ha : a ≤ 4/q := by
    have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
    unfold a
    rw [div_le_div_iff₀ hq hp]
    linarith only [mul_le_mul_of_nonneg_right h₃ hp.le,H.many]
  have ha' : 0 ≤ a := by
    have hq : 0 < (q:ℝ)-1 := by linarith only [H.many]
    unfold a t
    positivity
  have hsq : u^2 ≤ (4/(q:ℝ))^2 + 2*t := by
    change u^2 ≤ a*u+t at hu
    linarith only [hu,sq_nonneg (a-u),pow_le_pow_left₀ ha' ha 2]
  have hd : (d:ℝ) * (4/(q:ℝ))^2 ≤ 16*ℓ^2/q := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith only [hr]) hp.le
  have he : 124*ℓ^2/q = 3*(36*ℓ^2/q) + 16*ℓ^2/q := by ring
  refine ⟨?_,?_⟩
  · change (d:ℝ)*t ≤ _ at h₁
    change (d:ℝ)*(t+u^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) d),h₁,hd,he]
  rw [show 124*ℓ^2/q = (31/9)*(36*ℓ^2/q) by ring]
  linarith only [h₂]

end PaperB.Overlap107

-- Gap114
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem pair_gap114_wide (hq : 3 ≤ q) (hd : 0 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (_hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (Data114 d q)} (hu : IsOpen U)
    (hc : (flat114 q,productWord114 d) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z ∈ feasible114 d q, Z ∉ U → dev114 Z.1 < δ →
      phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ := by
  apply compact_gap114 (g:=fun Z => dev114 Z.1) feasible_compact114 hu phi_cont114
  · unfold dev114
    fun_prop
  intro Z hz ho he
  apply (profile114 hz hq hd he).upperStrict hl hb
  intro hi
  have e : Z = (flat114 q,productWord114 d) := hi.data114
  exact ho (e.symm ▸ hc)

end PaperB.Overlap107

-- Main114
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem spare114_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q) :
    q+1 ≤ d := by
  have H := wide_of_upper hq hl hb
  have h : (q:ℝ)+1 ≤ d := by linarith only [H.dp,H.many]
  exact_mod_cast h

theorem both_gaps114_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    {V : Set (Data114 d q)} (hv : IsOpen V)
    (hp : (flat114 q,productWord114 d) ∈ V) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      (∀ Z ∈ oneFeasible114 d q, Z ∉ U → onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - δ) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ V → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ) := by
  have hd := spare114_wide hq hl hb
  obtain ⟨u,hu',huu⟩ := one_gap114 hq (by omega) hu hc
  obtain ⟨v,hv',hvv⟩ := pair_gap114_wide hq (by omega) hl hb hs hv hp
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  refine ⟨v/(4*q), min u v,by positivity,lt_min hu' hv',?_,?_⟩
  · exact fun Z hz ho => (huu Z hz ho).trans (sub_le_sub_left (min_le_left _ _) _)
  intro Z hz ho hn
  have ht : dev114 Z.1 < v := by
    refine hn.bound.trans_lt ?_
    rw [show 2*(q:ℝ)*(v/(4*q)) = v/2 by field_simp; norm_num]
    linarith only [hv']
  exact (hvv Z hz ho ht).trans (sub_le_sub_left (min_le_right _ _) _)

end PaperB.Overlap107

-- TriangleTheta116
namespace PaperB.Overlap107

open Real Draw84

set_option maxHeartbeats 1500000

variable {d q : ℕ} {ℓ r : ℝ}

namespace WideScale

variable (H : WideScale d q ℓ r)

include H

theorem miss_band116 :
    (1-3*ℓ/q)*exp (-r) ≤ (1-1/((q:ℝ)-1))^(d-1) ∧
    (1-1/((q:ℝ)-1))^(d-1) ≤ exp (-r) := by
  have hq := H.qp
  have h₀ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h₁ : 0 < 1-1/((q:ℝ)-1) := sub_pos.mpr
    ((div_lt_one h₀).mpr (by linarith only [H.many]))
  have h₂ : 1-1/((q:ℝ)-1) ≤ 1 := sub_le_self _ (by positivity)
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  constructor
  · apply le_of_mul_le_mul_left _ hq
    have hm := missing_lower (show (100:ℝ) ≤ q by linarith only [H.many]) H.low H.eqn
    have hx := pow_le_pow_of_le_one h₁.le h₂ (Nat.sub_le d 1)
    rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']
    refine le_trans ?_ (mul_le_mul (show (q:ℝ)-1 ≤ q by linarith) hx
      (pow_nonneg h₁.le _) hq.le)
    linarith only [hm,mul_le_mul_of_nonneg_right H.high (exp_pos (-r)).le]
  have he : 1-1/((q:ℝ)-1) ≤ exp (-(1/((q:ℝ)-1))) := by
    linarith only [Real.add_one_le_exp (-(1/((q:ℝ)-1)))]
  refine (pow_le_pow_left₀ h₁.le he (d-1)).trans ?_
  rw [←exp_nat_mul,Nat.cast_sub hd,Nat.cast_one,exp_le_exp,mul_neg,neg_le_neg_iff,
    ←mul_div_assoc,le_div_iff₀ h₀]
  linarith only [H.eqn,H.low]

theorem theta_band116 :
    |((q:ℝ)-2)*(-theta116 d (q-1))/exp (-r)-1| ≤ 120*ℓ^2/q := by
  have hq := H.qp
  have h₁ : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have h₂ : 0 < (q:ℝ)-2 := by linarith only [H.many]
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hQ : 2 ≤ q-1 := by omega
  have hk : q-1 ≤ d := by omega
  have hc := H.small_uniform112 hQ (Nat.sub_le q 1)
  have hu : 12*ℓ^2/q ≤ 1/20 := by
    linarith only [H.theta116_small.2,show 36*ℓ^2/q = 3*(12*ℓ^2/q) by ring]
  obtain ⟨hl,hr⟩ := theta_ratio116 hQ hk (hc.trans hu)
  have hv : p (d-1) (q-1-1)/p d (q-1) ≤ 1+120*ℓ^2/q := by
    linarith only [hr,hc,show 120*ℓ^2/q = 10*(12*ℓ^2/q) by ring]
  have he := theta_exact116 hQ hk
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,
    show (q:ℝ)-1-1 = (q:ℝ)-2 by ring] at he
  rw [he,←mul_assoc,mul_div_cancel₀ _ h₂.ne']
  have h₃ : 0 ≤ (1-1/((q:ℝ)-1))^(d-1) := by
    have h₀ : 0 < (q:ℝ)-1 := by linarith only [H.many]
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one h₀).mpr (by linarith only [H.many]))) _
  have he' := exp_pos (-r)
  rw [abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [le_div_iff₀ he']
    refine le_trans ?_ (le_mul_of_one_le_right h₃ hl)
    refine le_trans ?_ H.miss_band116.1
    exact mul_le_mul_of_nonneg_right (by
      have h : 3*ℓ/q ≤ 120*ℓ^2/q := div_le_div_of_nonneg_right
        (by nlinarith only [H.lp]) hq.le
      linarith only [h]) he'.le
  rw [sub_le_iff_le_add,div_le_iff₀ he',add_comm,mul_comm _ (exp (-r))]
  exact mul_le_mul H.miss_band116.2 hv (by linarith only [hl]) he'.le

end WideScale

end PaperB.Overlap107

-- TriangleScale116
namespace PaperB.Overlap107

open Real

set_option maxHeartbeats 1600000

variable {d q : ℕ} {ℓ r : ℝ}

namespace WideScale

variable (H : WideScale d q ℓ r)

include H

theorem triangle_small116 : 10^11 * ℓ^3 ≤ (q:ℝ) := by
  have hl : 0 < ℓ := by linarith only [H.lp]
  have h := log_le_sub_one_of_pos (show 0 < ℓ/100 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [←log_le_log_iff (by positivity) H.qp,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [h,H.loglo,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end WideScale

end PaperB.Overlap107

-- Specific117
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

namespace WideScale

variable (H : WideScale d q ℓ r)

include H

theorem room117 : (d:ℝ) ≤ ((q:ℝ)-1)^2/10 := by
  have hl : ℓ ≤ ℓ^3 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) H.lp 2
    nlinarith only [mul_le_mul_of_nonneg_right hs (by linarith only [H.lp] : 0 ≤ ℓ)]
  have hr : 40*r ≤ q := by linarith only [H.high,hl,H.triangle_small116,H.lp]
  have h₁ : ((q:ℝ)/2)^2 ≤ ((q:ℝ)-1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [H.many]) 2
  rw [H.eqn]
  linarith only [h₁,mul_le_mul_of_nonneg_right hr H.qp.le]

theorem witness_one117 (x : Fin q → Fin q → ℝ) (hx : ∀ i j, x i j = x j i)
    (hz : (∑ i, rowMass117 oneN117 x i) = 0) :
    witness117 oneN117 (jump116 (theta116 d (q-1))) ((q:ℝ)-1) d x := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact witness_of117 one_sym117 (one_degree117 hq) hD (by linarith only [H.dp,H.many])
    (H.theta116_small.1.trans H.theta116_small.2) (le_refl 0)
    (by rw [mul_zero]; positivity) hx (one_cross_zero117 _ hz) (one_tensor117 hq ht.le)

theorem witness_two117 (x : Cell q → Cell q → ℝ) (hx : ∀ i j, x i j = x j i)
    (hz : (∑ i, rowMass117 twoN117 x i) = 0) :
    witness117 twoN117 (pairJump117 (theta116 d (q-1))) (((q:ℝ)-1)^2) d x := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact witness_of117 two_sym117 (two_degree117 hq) (by positivity)
    (by linarith only [H.dp,H.many]) (H.theta116_small.1.trans H.theta116_small.2)
    zero_le_one (by rw [mul_one]; exact H.room117) hx (two_cross_one117 _ hz)
    (two_tensor117 hq ht.le)

end WideScale

end PaperB.Overlap107

-- Quadratic117
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

namespace WideScale

variable (H : WideScale d q ℓ r)

include H

theorem params117 : 3 ≤ q ∧ q-1 ≤ d ∧ 0 < d ∧ 0 < mOne117 q ∧ 0 < mTwo117 q := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact ⟨hq,by omega,by omega,mul_pos H.qp hD,mul_pos (pow_pos H.qp _) (pow_pos hD _)⟩

theorem quadratic_one117 {Z : OneData114 d q} (hz : Z ∈ oneFeasible114 d q)
    (hb : Z ∈ oneBall117 d q (radius117 d (mOne117 q))) :
    onePhi114 Z.1 Z.2 ≤ Draw84.rate d q -
      mOne117 q/10 * energy117 oneN117 (mOne117 q) Z.1 Z.2 := by
  obtain ⟨hq,hd,hd',_,_⟩ := H.params117
  obtain ⟨W,hw,hu,he⟩ := one_reference117 hq hd
  have D := one_from_feasible114 hq hd hz
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hc : (Fintype.card (Fin q):ℝ) = q := by rw [Fintype.card_fin]
  have h := local_rate117 (M:=mOne117 q) hd' hc (one_degree117 hq) H.qp hD rfl hw
    (one_word_law114 hq hd) (fun a z h i => (one_mem117 _ _).mpr
      ((one_word_support114 a z h).1 i))
    (one_marginal117 hq hd) (one_second117 hq hd) H.witness_one117 D.centre D.law
    (fun a ha z hp => hu _ _ (D.support a ha z hp)) D.reversal hb
  have hc' := (joint117 D.centre (fun a ha => freq_law (D.law a ha) hd')).2
  rw [hc'] at h
  rw [←he]
  exact h

theorem quadratic_two117 {Z : Data114 d q} (hz : Z ∈ feasible114 d q)
    (hb : Z ∈ twoBall117 d q (radius117 d (mTwo117 q))) :
    phi Z.1 Z.2 ≤ 2*Draw84.rate d q -
      mTwo117 q/10 * energy117 twoN117 (mTwo117 q) (cell Z.1) Z.2 := by
  obtain ⟨hq,hd,hd',_,_⟩ := H.params117
  obtain ⟨W,hw,hu,he⟩ := two_reference117 hq hd
  have hx : Law (cell Z.1) := ⟨fun a => hz.1.1.1 a.1 a.2,hz.2.1⟩
  have hp (a) (ha : 0 < cell Z.1 a) : Law (Z.2 a) :=
    ⟨hz.1.1.2 a,mul_left_cancel₀ ha.ne' ((hz.2.2.1 a).trans (mul_one _).symm)⟩
  have hs (a) (ha : 0 < cell Z.1 a) (z) (hp' : 0 < Z.2 a z) : valid a z := by
    by_contra hn
    exact (mul_pos ha hp').ne' (hz.2.2.2.1 a z hn)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hc : (Fintype.card (Cell q):ℝ) = (q:ℝ)^2 := by simp [Cell,sq]
  have h := local_rate117 (M:=mTwo117 q) hd' hc (two_degree117 hq)
    (pow_pos H.qp _) (pow_pos hD _) rfl hw
    (product_law114 hq hd) (fun a z h i => (two_mem117 _ _).mpr
      ((product_support114 a z h).1 i))
    (pair_one117 hq hd) (pair_second117 hq hd) H.witness_two117 hx hp
    (fun a ha z hp' => hu _ _ (hs a ha z hp')) hz.2.2.2.2 hb
  rw [←he]
  exact h

end WideScale

end PaperB.Overlap107

-- Localize117
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q : ℕ}

theorem window_gap117_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      (∀ Z ∈ oneFeasible114 d q, Z ∉ oneBall117 d q (window117 n) →
        onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - mOne117 q/10*(window117 n)^2) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ twoBall117 d q (window117 n) → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - mTwo117 q/10*(window117 n)^2) := by
  have H := wide_of_upper hq hl hb
  obtain ⟨_,hd,hp,ho,ht⟩ := H.params117
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  obtain ⟨hu,hc⟩ := one_ball117 hq hd (radius_pos117 hd' ho)
  obtain ⟨hv,hp'⟩ := two_ball117 hq hd (radius_pos117 hd' ht)
  obtain ⟨ε,δ,hε,hδ,h₁,h₂⟩ := both_gaps114_wide hq hl hb hs hu hc hv hp'
  have small (M : ℝ) : ∀ᶠ n in atTop, M/10*(window117 n)^2 ≤ δ := by
    have hh := (window_tendsto117.pow 2).const_mul (M/10)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact hh.eventually (ge_mem_nhds hδ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [small (mOne117 q),small (mTwo117 q)] with n hn hm
  constructor
  · intro Z hz ho'
    by_cases h : Z ∈ oneBall117 d q (radius117 d (mOne117 q))
    · exact (H.quadratic_one117 hz h).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ho') (by positivity)) _)
    exact (h₁ Z hz h).trans (sub_le_sub_left hn _)
  intro Z hz ht' hε'
  by_cases h : Z ∈ twoBall117 d q (radius117 d (mTwo117 q))
  · exact (H.quadratic_two117 hz h).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ht') (by positivity)) _)
  exact (h₂ Z hz h hε').trans (sub_le_sub_left hm _)

end PaperB.Overlap107

-- Main117
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q : ℕ}

theorem tails117_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        pairMean115 e (singleSet115 V d q (oneBall117 d q (window117 n))ᶜ) < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        pairMean115 e (pairedSet115 V d q
          {Z | Z ∉ twoBall117 d q (window117 n) ∧ near114 Z.1 ε}) < η := by
  obtain ⟨ε,hε,hw⟩ := window_gap117_wide hq hl hb hs
  obtain ⟨_,_,hd,h₁,h₂⟩ := (wide_of_upper hq hl hb).params117
  refine ⟨ε,hε,?_⟩
  intro k η hη
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hw.and
    ((window_small117 q d k h₁ hη).and (window_small117 (q*q) d k h₂ hη)))
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨⟨ha,hb'⟩,h₃,h₄⟩ := hn _ hV
  dsimp only
  rw [pairMean_eq115,pairMean_eq115]
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (h₃ (Draw84.rate d q))
    exact single_count115 e hd (fun Z hz ho => ha Z hz ho)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (h₄ (2*Draw84.rate d q))
  exact paired_count115 e hd (fun Z hz ho => hb' Z hz ho.1 ho.2)

end PaperB.Overlap107

-- Reduce118
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

private theorem single_in118 {V : Type} [Fintype V] {U : Set (OneData114 d q)}
    {f : V → Fin q × (Fin d → Fin q)} (hv : ∀ v, validOne114 (f v).1 (f v).2)
    (h : singleData115 f ∈ U) : f ∈ singleSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

private theorem pair_in118 {V : Type} [Fintype V] {U : Set (Data114 d q)}
    {f : V → Cell q × (Fin d → Cell q)} (hv : ∀ v, valid (f v).1 (f v).2)
    (h : pairedData115 f ∈ U) : f ∈ pairedSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

theorem reduce118_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        |pairMean115 e (singleSet115 V d q (balancedOne118 d q ε)) -
          central118 J oneN117 (singleSet115 V d q (oneBall117 d q (window117 n)))| < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        |pairMean115 e (pairedSet115 V d q (balancedTwo118 d q ε)) -
          central118 J twoN117 (pairedSet115 V d q (twoBall117 d q (window117 n)))| < η := by
  obtain ⟨δ,hδ,ht⟩ := tails117_wide hq hl hb hs
  have hd : 0 < d := by have := spare114_wide hq hl hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₁,h₁⟩ := inside118 hq hd he
  obtain ⟨n₂,h₂⟩ := ht k η hη
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨ha,hb'⟩ := h₁ V ((max_le_iff.mp hV).1)
  obtain ⟨hc,hd'⟩ := h₂ V J e ((max_le_iff.mp hV).2)
  dsimp only
  rw [←single_central118 e hd,←paired_central118 e hd]
  constructor
  · have h := diff118 e (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V))))
      (singleSet115 V d q (balancedOne118 d q ε))
      (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V)))ᶜ)
      (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,ha f hf⟩)
      (fun _ hf hn => single_in118 (mem_filter.mp hf).2.1
        (fun ho => hn (single_in118 (mem_filter.mp hf).2.1 ho)))
    rw [abs_of_nonneg h.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hc
  have h := diff118 e (pairedSet115 V d q (twoBall117 d q (window117 (Fintype.card V))))
    (pairedSet115 V d q (balancedTwo118 d q ε))
    (pairedSet115 V d q {Z | Z ∉ twoBall117 d q (window117 (Fintype.card V)) ∧ near114 Z.1 δ})
    (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,hb' f hf⟩)
    (by
      intro f hf hn
      obtain ⟨_,hv,hf'⟩ := mem_filter.mp hf
      exact pair_in118 hv ⟨(fun ho => hn (pair_in118 hv ho)),
        (fun i => (hf'.1 i).le.trans hεδ),(fun i => (hf'.2 i).le.trans hεδ)⟩)
  rw [abs_of_nonneg h.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hd'

end PaperB.Overlap107

-- Main118
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem moments118_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * |exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 -
        localMean118 V J oneN117 (mOne117 q) (oneμ118 d q)| < η ∧
      (n:ℝ)^k * |exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 -
        localMean118 V J twoN117 (mTwo117 q) (twoμ118 d q)| < η := by
  obtain ⟨δ,hδ,ht⟩ := reduce118_wide hq hl hb hs
  have hd : q-1 ≤ d := by have := spare114_wide hq hl hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₀,hn⟩ := ht ε he hεδ k η hη
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  have h := hn V J e hV
  dsimp only at h ⊢
  rw [first_moment118,square_moment118] at h
  rw [←scaled_one118 e hq hd,←scaled_two118 e hq hd,←mul_sub,←mul_sub]
  simp only [abs_mul,abs_of_pos (exp_pos _),←mul_assoc,moment118,pow_one]
  simpa only [←mul_assoc] using h

end PaperB.Overlap107
