module
public import JSUpperCriterion

@[expose] public section

/-!
Sufficient condition on the core side. The overlap penalty is strictly
negative as soon as 2 log q - d/q pays for the coupon mass and a tolerance
of order (log q)^2 q^(-1/8). This proof works for fixed d and q.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 2000000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

def coreSlack (d q : ℕ) : Prop :=
  let r := (d:ℝ)/q
  let T := 2*log (q:ℝ)
  r + 4*((q:ℝ)*exp (-r)) + 30000*T^2*tol q ≤ T

theorem coreWide (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q) :
    WideScale d q (2*log (q:ℝ)) ((d:ℝ)/q) := by
  obtain ⟨hq,hr,ht⟩ := h
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (d:ℝ) = ((d:ℝ)/q)*q := (div_mul_cancel₀ _ hp.ne').symm
  have hm : q * exp (-((d:ℝ)/q)) ≤ 1 := by
    rw [exp_neg, ←div_eq_mul_inv,div_le_one (exp_pos _),←log_le_iff_le_exp hp]
    have hle := (one_le_div hp).mp (show 1 ≤ (d:ℝ)/q by linarith only [hr,hl])
    linarith only [hr,log_le_log hp hle]
  refine ⟨by linarith only [hr,ht,hl],?_,by linarith only [hr,hl],he,ht,
    by linarith,by linarith only [hr,ht,hl],by linarith only [hr,ht,hl,hm]⟩
  rw [←log_le_log_iff (by norm_num) hp,log_pow]
  push_cast
  linarith only [hl,hr,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem WideScale.overlapError (H : WideScale d q ℓ r) :
    r*(1/(q:ℝ)) ≤ ℓ^2*tol q ∧ 2/√q ≤ 2*(ℓ^2*tol q) ∧ 0 < ℓ^2*tol q := by
  have ht := H.tol_bounds
  have hl : 1 ≤ ℓ^2 := by nlinarith only [H.lp]
  have h : r ≤ ℓ^2 := by nlinarith only [H.lp,H.high]
  refine ⟨mul_le_mul h ht.2.2.2 (by positivity) (sq_nonneg _),?_,mul_pos (by linarith only [hl]) ht.1⟩
  rw [show 2/√q = 2*(1/√q) by ring]
  exact mul_le_mul_of_nonneg_left
    (ht.2.2.1.trans (le_mul_of_one_le_left ht.1.le hl)) (by norm_num)

theorem WideScale.edgeCost (H : WideScale d q ℓ r) :
    -(r/2 + ℓ^2*tol q) ≤ (d:ℝ)/2 * log (1-1/(q:ℝ)) := by
  have hq := H.qp
  have h₁ : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have h₂ : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one hq).mpr (by linarith only [H.many]))
  have h := log_le_sub_one_of_pos (inv_pos.mpr h₂)
  have hi : (1-1/(q:ℝ))⁻¹-1 = 1/((q:ℝ)-1) := by field_simp; ring
  rw [log_inv,hi] at h
  have ht : (d:ℝ)/2 * (1/((q:ℝ)-1)) ≤ r/2 + r*(1/(q:ℝ)) := by
    rw [H.eqn]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ q by linarith only [H.many])
      (show 0 ≤ r by linarith only [H.low])]
  linarith only [ht,H.overlapError.1,mul_le_mul_of_nonneg_left h (show 0 ≤ (d:ℝ)/2 by positivity)]

theorem corePositive (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q) (hc : coreSlack d q) :
    (2*log (q:ℝ))^2 * tol q ≤ Draw84.rate d q := by
  have H := coreWide hl h
  have hq := H.params117.1
  have hd := H.params117.2.1
  have hcoupon := left_coupon140 (d:=d) (Q:=q-1) (r:=(d:ℝ)/q) (by omega) hd
    (by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,sub_add_cancel]; exact H.eqn)
    (by linarith only [hl,h.2.1])
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hcoupon
  unfold coreSlack at hc
  dsimp only at hc
  unfold Draw84.rate
  linarith only [hc,H.edgeCost,hcoupon,H.overlapError.2.2,exp_pos (-((d:ℝ)/q)),
    mul_pos H.qp (exp_pos (-((d:ℝ)/q)))]

theorem coreGap (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q) (hc : coreSlack d q) :
    (d:ℝ)*q/(2*((q:ℝ)-1)^2) + q*exp (-((d:ℝ)/q)) - (log q - 2/√q) +
      errS q ((d:ℝ)/q) ≤ (-((2*log (q:ℝ))^2 * tol q))/100 := by
  have H := coreWide hl h
  unfold coreSlack at hc
  dsimp only at hc
  linarith only [H.tangent,H.err,H.overlapError.1,H.overlapError.2.1,H.overlapError.2.2,
    mul_pos H.qp (exp_pos (-((d:ℝ)/q))),hc]

theorem coreCriterion (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q) (hc : coreSlack d q) :
    ProfileCriterion d q := by
  have H := coreWide hl h
  refine ⟨H,?_⟩
  intro x P D hn
  by_contra! hcomp
  have hs := H.overlapError.2.2.le.trans (corePositive hl h hc)
  have hz : dev x = 0 := by
    obtain ⟨σ,P',D',ha,hp⟩ := D.align
    have hv := D'.cost (ℓ:=0) (ε:=-((2*log (q:ℝ))^2 * tol q))
      (by linarith only [H.many]) (by linarith only [H.big]) (by have := H.qp; positivity)
      (coreGap hl h hc) (by rw [hp]; exact hcomp)
      (D'.coarse108_wide H (fun i hi => (ha.diagonal i).mp hi) hs (H.covers113 D' ha))
    rw [dev_permute,zero_mul,zero_add,neg_mul] at hv
    apply le_antisymm _ (dev_nn x)
    apply le_of_mul_le_mul_left _ H.overlapError.2.2
    rw [mul_zero]
    linarith only [hv,show 0 ≤ (tinyCount (permuteCols x σ):ℝ)/q by positivity]
  exact hn (D.flat_unique_wide H hs hz (H.covers113 D (flat_aligned D.bal hz)) hcomp).2

theorem frozenCoreSlack (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q) (hc : coreSlack d q) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) :=
  frozenFromProfile (coreCriterion hl h hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.corePositive
#print axioms PaperB.Overlap107.coreCriterion
#print axioms PaperB.Overlap107.frozenCoreSlack
