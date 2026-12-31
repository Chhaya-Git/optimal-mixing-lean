module
public import BothSets111
public import PairWeight111

@[expose] public section

/-! Exclusion cost for a pair of marked letters. The defect g measures
the gap between log q and the smallest expected count of a required
label in the tail. Each intersection costs at most h expected draws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ} {I J : Finset (Fin q)} {g h : ℝ}

structure SmallLines111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (g h : ℝ) : Prop where
  g0 : 0 ≤ g
  h0 : 0 ≤ h
  rows : ∀ i ∈ I, log (q:ℝ) - g ≤ (d:ℝ)*lineRow t i
  cols : ∀ j ∈ J, log (q:ℝ) - g ≤ (d:ℝ)*lineCol t j
  cells : ∀ i ∈ I, ∀ j ∈ J, (d:ℝ)*t (i,j) ≤ h

theorem SmallLines111.exclude (H : SmallLines111 d I J t g h)
    {A B : Finset (Fin q)} (hA : A ⊆ I) (hB : B ⊆ J) (ha : A.card ≤ 2) (hb : B.card ≤ 2) :
    (d:ℝ)*(blockMass111 t A B - 1) ≤
      4*h + 4*g - ((A.card:ℝ)+(B.card:ℝ))*log (q:ℝ) := by
  have ha' : (A.card:ℝ) ≤ 2 := by exact_mod_cast ha
  have hb' : (B.card:ℝ) ≤ 2 := by exact_mod_cast hb
  have h₁ := sum_le_sum (s:=A) (fun i hi => H.rows i (hA hi))
  have h₂ := sum_le_sum (s:=B) (fun j hj => H.cols j (hB hj))
  have h₃ := sum_le_sum (s:=A) (fun i hi => sum_le_sum (s:=B)
    (fun j hj => H.cells i (hA hi) j (hB hj)))
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at h₁ h₂ h₃
  have h₄ : (A.card:ℝ) * ((B.card:ℝ)*h) ≤ 2*(2*h) :=
    mul_le_mul ha' (mul_le_mul_of_nonneg_right hb' H.h0)
      (mul_nonneg (by positivity) H.h0) (by norm_num)
  unfold blockMass111
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right ha' H.g0,
    mul_le_mul_of_nonneg_right hb' H.g0]

theorem weight_axis111 (i k : Fin q) :
    exp (-((({i,k} : Finset (Fin q)).card:ℝ))*log (q:ℝ)) =
      (q:ℝ)⁻¹ * (if i = k then 1 else (q:ℝ)⁻¹) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  by_cases h : i = k
  · subst k
    simp [exp_neg,exp_log hq]
  rw [card_pair h,ite_eq_right h]
  push_cast
  rw [show -(2:ℝ)*log (q:ℝ) = -log (q:ℝ) + -log (q:ℝ) by ring,exp_add,exp_neg,exp_log hq]

def tailCost111 (q : ℕ) (g h : ℝ) := exp (4*h + 4*g) * ((q:ℝ)⁻¹)^2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.SmallLines111.exclude
#print axioms PaperB.Overlap107.weight_axis111
