module
public import Small112

@[expose] public section

/-! Remove the derivative contributions of positive large cells using
the forward comparison. The remainder is signed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {a : Cell q}

def heavy112 (I J : Finset (Fin q)) (t : Cell q → ℝ) :=
  (largeCells t).filter (fun b => b.1 ∈ I ∧ b.2 ∈ J ∧ 0 < change111 t b)

def term112 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) (b : Cell q) :=
  slope111 (d+1) t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) /
    covChance111 (mix111 t u) (d+1) I J

theorem split_slope112 (ht : Law t) (d : ℕ) (I J : Finset (Fin q)) (u : ℝ) :
    subsetSlope111 (d+1) I J t u =
      (∑ b ∈ (heavy112 I J t)ᶜ, term112 d I J t u b) +
       ∑ b ∈ heavy112 I J t, term112 d I J t u b := by
  rw [subsetSlope111,slope_pattern111 ht,sum_compl_add_sum]
  simp only [term112,slope111,change111,product111,Nat.cast_succ,
    mul_sum,mul_assoc,←sum_div,covChance111]

theorem heavy_good112
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (b : Cell q) (hb : b ∈ heavy112 I J t) : GoodCell t (tol q) b := by
  obtain ⟨hl,hi,hj,_⟩ := mem_filter.mp hb
  exact ⟨(mem_filter.mp hl).2,hr _ hi,hc _ hj⟩

theorem Scale.heavy_price112 (H : Scale (d+1) q ℓ r) (ht : Law t)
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
#print axioms PaperB.Overlap107.split_slope112
#print axioms PaperB.Overlap107.Scale.heavy_price112
