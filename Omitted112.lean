module
public import Short112
public import InitialMass111

@[expose] public section

/-! Bound the cost of eliminating every omitted label at once. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r τ Q : ℝ} {a : Fin q} {I : Finset (Fin q)} {p : Fin q → ℝ}

theorem defect112 {x : ℝ} (hx : 0 ≤ x) (ht : 0 < τ) (hu : τ ≤ 1)
    (h : τ ≤ |x-1|) : τ^2 ≤ 9 * (√x-1)^2 := by
  have hz : τ ≤ 3 * |√x-1| := by
    rcases le_total (√x) 2 with hs|hs
    · have he : x-1 = (√x+1)*(√x-1) := by rw [←sq_sub_sq,sq_sqrt hx,one_pow]
      rw [he,abs_mul,abs_of_nonneg (show 0 ≤ √x+1 by positivity)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    linarith only [hs,hu,le_abs_self (√x-1)]
  have ha := pow_le_pow_left₀ ht.le hz 2
  rw [mul_pow,sq_abs] at ha
  linarith only [ha]

theorem omitted112 (hp : Law p) (hQ : 0 ≤ Q) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : I ⊆ univ.erase a) (hb : ∀ i ≠ a, i ∉ I → τ ≤ |Q*p i-1|) :
    (((q-1:ℕ):ℝ) - ((max 1 I.card:ℕ):ℝ)) * τ^2 ≤ 9 * lineCost111 Q a p := by
  let A := univ.erase a
  have hc : A.card = q-1 := by simp [A]
  have h₁ : (((q-1:ℕ):ℝ) - ((max 1 I.card:ℕ):ℝ)) ≤ ((A \ I).card:ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    rw [show (univ.erase a).card = q-1 from hc]
    exact sub_le_sub_left (Nat.cast_le.mpr (le_max_right 1 I.card)) _
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
  rw [←nsmul_eq_mul,←sum_const,lineCost111,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=A) (t:=I))
    (fun i _ _ => mul_nonneg (by norm_num) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  have hh := mem_sdiff.mp hi
  exact defect112 (mul_nonneg hQ (hp.nn i)) ht hu (hb i (mem_erase.mp hh.1).1 hh.2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.defect112
#print axioms PaperB.Overlap107.omitted112
