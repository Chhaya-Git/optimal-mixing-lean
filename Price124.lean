module
public import SimpleBM50

@[expose] public section

/-! Each step in the simplicity test has a uniform lower price,
and that price over the whole pairing is independent of its size. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

theorem price124 {n d q t : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hbig : 4*q*(2*(d+1)*d) ≤ n) (ht : n ≤ 2*q*t) :
    Real.exp (-(4*(q:ℝ)*(2*(d+1)*d)/n)) * (t:ℝ) ≤ ((t-2*(d+1)*d:ℕ):ℝ) := by
  let B := 2*(d+1)*d
  have hb : 4*q*B ≤ n := hbig
  have hbt : B ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by positivity)
    linarith only [hb,ht,Nat.zero_le (q*B)]
  have hb' : 4*(q:ℝ)*B ≤ n := by exact_mod_cast hb
  have ht' : (n:ℝ) ≤ 2*(q:ℝ)*t := by exact_mod_cast ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let a := 2*(q:ℝ)*B/n
  have ha : a ≤ 1/2 := by
    unfold a
    rw [div_le_iff₀ hn']
    linarith only [hb']
  have he : -(4*(q:ℝ)*(2*(d+1)*d)/n) = -2*a := by
    unfold a B
    push_cast
    ring
  rw [he,Nat.cast_sub hbt]
  refine (mul_le_mul_of_nonneg_right (RateBL50.decay (by unfold a; positivity) ha)
    (Nat.cast_nonneg t)).trans ?_
  change (1-a)*t ≤ (t:ℝ)-B
  have hx : (B:ℝ) ≤ a*t := by
    rw [show a*(t:ℝ) = (B:ℝ)*(2*(q:ℝ)*t)/n by unfold a; ring,le_div_iff₀ hn']
    exact mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)
  linarith only [hx]

theorem power124 {n d q m : ℕ} (hn : 0 < n) (hm : n*d = 2*m) :
    Real.exp (-(4*(q:ℝ)*(2*(d+1)*d)/n))^m = Real.exp (-(2*(q:ℝ)*(2*(d+1)*d)*d)) := by
  have h : (n:ℝ)*d = 2*m := by exact_mod_cast hm
  rw [←Real.exp_nat_mul,show (m:ℝ) = n*(d:ℝ)/2 by linarith only [h]]
  congr 1
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.price124
#print axioms PaperB.Overlap107.power124
