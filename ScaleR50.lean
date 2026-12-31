module
public import DegreeR50

@[expose] public section

/-! Numerical hypotheses for one scale. Here r bounds the
number of frozen vertices, H is the tolerated fraction of deficient
centres, and z is the threshold on their score. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace ScaleR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50 DegreeR50

def rate (p : ℝ) := p / (1-p)

structure Scale (n q m : ℕ) (d r H z A R : ℝ) : Prop where
  degree : 0 ≤ d
  density : d / n < 1
  colors : 0 < q
  threshold : 2 ≤ m
  spectral : 20000*d ≤ H*(q:ℝ)^2
  truncation : 0 ≤ A
  distance : 2*A+2 < R
  positive : 0 ≤ z
  small : 4*z ≤ exp (-R)*q
  budget :
    let p := d / n
    let u := rate p
    (m:ℝ)/(m-1) * (d + q/10) + (u-p)*r + A/(R-2*A-2)*(u*r) ≤ R * q

lemma cost (hp' : p < 1) : p ≤ rate p ∧ exp (-rate p) ≤ 1-p := by
  have h₁ := sub_pos.mpr hp'
  constructor
  · rw [rate,le_div_iff₀ h₁]
    linarith only [sq_nonneg p]
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) h₁.le)
  unfold rate
  field_simp
  linarith

variable (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
include L

theorem expense (P : Plan G C) (hr : ((frozen P m).card:ℝ) ≤ r)
    (hg : gate G (frozen P m) (Fintype.card C) d v) :
    CentresT50.expense (alpha P (frozen P m)) (frozen P m)
      (rate (d/Fintype.card V)) A R v := by
  let p := d / Fintype.card V
  let u := rate p
  let t := ((frozen P m).card:ℝ)
  let c := (m:ℝ)/(m-1)
  have hm : 1 < (m:ℝ) := by exact_mod_cast L.threshold
  have hc : 1 ≤ c := (one_le_div (by linarith : 0 < (m:ℝ)-1)).mpr (by linarith)
  have hp : 0 ≤ p := div_nonneg L.degree (Nat.cast_nonneg _)
  have hu : p ≤ u := (cost L.density).1
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have h₁ := (ChargeR50.total L.threshold P v).trans
    (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hc))
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)
  have ha : 0 ≤ A/(R-2*A-2) := div_nonneg L.truncation (by linarith [L.distance])
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp.trans hu)) ha
  have h₄ := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hp ht)
  unfold CentresT50.expense
  have hb := L.budget
  dsimp only [t,c,u,p] at *
  linarith only [h₁,h₂,h₃,h₄,hb]

end ScaleR50
#print axioms ScaleR50.cost
#print axioms ScaleR50.expense
