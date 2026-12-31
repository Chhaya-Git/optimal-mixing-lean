module
public import PairRate107
public import Localise107

@[expose] public section

/-! Turn the upper bound for the word correction into localisation.
The analytic covering estimate appears explicitly as a hypothesis. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

def loss (x : Fin q → Fin q → ℝ) :=
  (∑ i ∈ (J x)ᶜ, rowS x i) + ∑ i ∈ J x, (1-R x i i)

def star (x : Fin q → Fin q → ℝ) := dev x - 1/4 * loss x

theorem loss_nn (H : Balanced x) : 0 ≤ loss x := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  refine add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun i _ => sub_nonneg.mpr ?_)
  have h := single_le_sum (f:=x i) (fun j _ => H.nn i j) (mem_univ i)
  rw [H.row] at h
  simpa only [R,mul_div_cancel₀ _ hp.ne'] using mul_le_mul_of_nonneg_left h hp.le

theorem dev_nn (x : Fin q → Fin q → ℝ) : 0 ≤ dev x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {M e ε ℓ : ℝ}

def Coarse (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (M e : ℝ) :=
  correction x P ≤ M/q * star x + e*(dev x/q) + (d:ℝ)/2*hbar x P

private theorem absorb {n S T Q D I A h c : ℝ}
    (hQ : 2 < Q) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hm : ℓ ≤ 25*M) (hf : D*Q/(2*(Q-1)^2)+M-A+e ≤ ε/100)
    (hr : 0 ≤ -I + D/2*(S/(Q-1)^2) - D/2*h + c)
    (hi : A*(S/Q)+n/(100*Q^2) ≤ I)
    (hc : c ≤ M/Q*(S-1/4*T) + e*(S/Q) + D/2*h) :
    ℓ*T+n/Q ≤ ε*S := by
  have hr' : 0 ≤ D/2*(S/(Q-1)^2) + M/Q*(S-1/4*T) + e*(S/Q) -
      (A*(S/Q)+n/(100*Q^2)) := by linarith only [hr,hi,hc]
  have heq : 100*Q*(D/2*(S/(Q-1)^2) + M/Q*(S-1/4*T) + e*(S/Q) -
      (A*(S/Q)+n/(100*Q^2))) =
      100*S*(D*Q/(2*(Q-1)^2)+M-A+e) - 25*M*T - n/Q := by
    have h1 : 0 < Q := by linarith only [hQ]
    have h2 : 0 < Q-1 := by linarith only [hQ]
    field_simp
    ring
  have hp := mul_nonneg (show 0 ≤ 100*Q by linarith only [hQ]) hr'
  rw [heq] at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hf hs,mul_le_mul_of_nonneg_right hm ht]

theorem Profile.cost (D : Profile x P) (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ))
    (hm : ℓ ≤ 25*M)
    (hf : (d:ℝ)*q/(2*((q:ℝ)-1)^2)+M-(log q-2/√q)+e ≤ ε/100)
    (hcomp : 2*Draw84.rate d q ≤ phi x P) (hc : Coarse x P M e) :
    ℓ*loss x + (tinyCount x:ℝ)/q ≤ ε*dev x :=
  absorb (size D.bal) (dev_nn x) (loss_nn D.bal) hm hf
    ((sub_nonneg.mpr hcomp).trans D.linear) (row_overlap D.bal hq hl) hc

theorem Profile.close (D : Profile x P) (hq : (100:ℝ) ≤ q) (hl : 1000 ≤ log (q:ℝ))
    (hℓ : 3 ≤ ℓ) (hm : ℓ ≤ 25*M)
    (hf : (d:ℝ)*q/(2*((q:ℝ)-1)^2)+M-(log q-2/√q)+e ≤ ε/100)
    (hcomp : 2*Draw84.rate d q ≤ phi x P) (hc : Coarse x P M e)
    (hs : 0 < dev x) (he : ε*q ≤ (q:ℝ)^(9/10:ℝ)) :
    ((J x)ᶜ.card:ℝ)+(∑ i ∈ J x, (1 - R x i i)) ≤ (q:ℝ)^(9/10:ℝ) :=
  localise D.bal hℓ hs (D.cost hq hl hm hf hcomp hc) he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.loss_nn
#print axioms PaperB.Overlap107.Profile.cost
#print axioms PaperB.Overlap107.Profile.close
