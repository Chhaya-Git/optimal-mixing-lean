module
public import Joint95

@[expose] public section

namespace PaperB.Redraw93
open Real

/-- Removing at most 2d/ℓ² labels increases the exponent d/p by at most 9. -/
theorem jensen96_room {d ℓ p r : ℝ} (hl : 100 ≤ ℓ) (hd : 0 < d) (hp : 0 < p)
    (hload : d/p ≤ 2*ℓ) (hr : p-2*d/ℓ^2 ≤ r) :
    0 < r ∧ 4*d/9 ≤ ℓ*r ∧ d/r ≤ d/p+9 := by
  have hl₀ : 0 < ℓ := by linarith
  have hloss : ℓ*(2*d/ℓ^2) ≤ d/18 := calc
    _ = 2*d/ℓ := by field_simp
    _ ≤ d/18 := (div_le_iff₀ hl₀).mpr (by
      linarith only [hd, mul_le_mul_of_nonneg_right hl hd.le])
  have hroom : 4*d/9 ≤ ℓ*r := by
    linarith only [hloss, (div_le_iff₀ hp).mp hload, mul_le_mul_of_nonneg_left hr hl₀.le]
  have hr₀ : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hroom) hl₀.le
  refine ⟨hr₀, hroom, (div_le_iff₀ hr₀).mpr ?_⟩
  have hshift : (p-r)*(d/p) ≤ 9*r := calc
    _ ≤ 2*d/ℓ^2*(d/p) := mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
    _ ≤ 2*d/ℓ^2*(2*ℓ) := mul_le_mul_of_nonneg_left hload (by positivity)
    _ = 4*d/ℓ := by field_simp; norm_num
    _ ≤ 9*r := (div_le_iff₀ hl₀).mpr (by linarith only [hroom])
  linarith only [hshift, div_mul_cancel₀ d hp.ne']

/-- Jensen lower bound for the final redraw. The surplus H d/ℓ in
the sum of logarithmic costs increases the exponent by at most 4H. -/
theorem jensen96 {d ℓ p r a B H : ℝ} (hl : 100 ≤ ℓ) (hd : d = exp ℓ)
    (hp : 0 < p) (hload : d/p ≤ ℓ-2*log ℓ+B) (hB : B ≤ ℓ) (hH : 0 ≤ H)
    (hr : p-2*d/ℓ^2 ≤ r) (ha : a ≤ d+H*d/ℓ) :
    ℓ*exp (-(B+10+4*H))/2 ≤ r*exp (-(a/r)) := by
  have hl₀ : 0 < ℓ := by linarith
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hload' : d/p ≤ 2*ℓ := by
    linarith only [hload, hB, log_nonneg (show 1 ≤ ℓ by linarith)]
  obtain ⟨hr₀,hroom,hshift⟩ := jensen96_room hl hd₀ hp hload' hr
  have hgain : H*d/ℓ ≤ 4*H*r := by
    apply (div_le_iff₀ hl₀).mpr
    linarith only [mul_le_mul_of_nonneg_left (show d ≤ 4*(ℓ*r) by
      linarith only [hd₀,hroom]) hH]
  have hrate : a/r ≤ ℓ-2*log ℓ+B+9+4*H := by
    apply (div_le_iff₀ hr₀).mpr
    linarith only [ha,hgain,(div_le_iff₀ hr₀).mp (hshift.trans (add_le_add_left hload 9))]
  have hfactor : exp (-(ℓ-2*log ℓ+B+9+4*H)) = exp (-(B+9+4*H))*ℓ^2/d := by
    rw [show -(ℓ-2*log ℓ+B+9+4*H) = -(B+9+4*H)+(log ℓ+log ℓ)-ℓ by ring,
      exp_sub, exp_add, exp_add, exp_log hl₀, ← hd, sq]
  calc
    _ ≤ ℓ*exp (-(B+9+4*H))/4 := by
      have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
      rw [show -(B+9+4*H) = -(B+10+4*H)+1 by ring, exp_add]
      linarith only [mul_le_mul_of_nonneg_left he
        (show 0 ≤ ℓ*exp (-(B+10+4*H)) by positivity)]
    _ = d/(4*ℓ)*exp (-(ℓ-2*log ℓ+B+9+4*H)) := by
      rw [hfactor]
      field_simp
    _ ≤ r*exp (-(a/r)) :=
      mul_le_mul ((div_le_iff₀ (by positivity : 0 < 4*ℓ)).mpr
        (by linarith only [hd₀,hroom])) (exp_le_exp.mpr (neg_le_neg hrate))
        (exp_pos _).le hr₀.le

end PaperB.Redraw93
#print axioms PaperB.Redraw93.jensen96_room
#print axioms PaperB.Redraw93.jensen96
