module
public import PositiveCost113

@[expose] public section

/-! For a positive light cell, interpolation increases its mass only up
to the final mass. This keeps the exponential correction in range. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem Scale.positive113 (H : Scale (d+1) q ℓ r) (ht : Law t)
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
#print axioms PaperB.Overlap107.Scale.positive113
