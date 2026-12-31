module
public import PairBS50

@[expose] public section

/-! One tilt suffices throughout the ball of radius 32 times the square root of the order. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace ScaleBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open FormBO50

def level (n d : ℕ) (a : V → ℝ) (σ : ℝ) :=
  4992*√(d:ℝ)*n + (d:ℝ)/n * (∑ i, a i) * (∑ i, σ*a i)

def tilt (d : ℕ) := 1/(512*√(d:ℝ))

lemma active (H : Range n d q ℓ) : 2*tilt d*(ℓ^24)^2 ≤ 1/100 := by
  have h : 10^6*ℓ^96 ≤ d := H.data.log ▸ MarginU50.power H.data.min (by decide : 96 ≤ 100)
  have hp : ℓ^48 ≤ √(d:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,show 48*2=96 by decide]
    linarith only [h,show 0 ≤ ℓ^96 by positivity]
  have hd := H.data.hd
  unfold tilt
  field_simp
  linarith only [hp,sqrt_nonneg (d:ℝ)]

lemma cancel (n m z u t a : ℝ) (hn : 0 < n) (hu : 0 < u)
    (hm : n*u^2 = 2*m) (hz : z=1/(512*u)) (ha : 0 ≤ a) (hv : a ≤ 1024*n) :
    m*(2*z*σ*(t/n)^2+204/100*z^2*(a/n)^2) -
      z*(4992*u*n + u^2/n*t*(σ*t)) ≤ -(567/100)*n := by
  rw [show m=n*u^2/2 by linarith,hz]
  field_simp
  linarith only [pow_le_pow_left₀ ha hv 2]

theorem evaluate (a : I → ℝ) (g : V → I) (H : Range (Fintype.card V) d q ℓ)
    (h : Fintype.card V*d=2*m) (ha : ∀ i, |a i| ≤ ℓ^24)
    (hs : |σ|=1) (he : energy (a ∘ g) ≤ 1024*Fintype.card V) :
    mgf (ModeBE50.empirical (HistBE50.freq g) (Fintype.card V)) a (fun i => σ*a i) (tilt d)^m /
      exp (tilt d*level (Fintype.card V) d (a ∘ g) σ) ≤ exp (-(567/100)*Fintype.card V) := by
  have hn := Nat.cast_pos.mp H.data.hn
  have hd := H.data.hd
  have hp := ModeBE50.law (HistBE50.total g) hn
  have ht := PairBS50.exponential hp ha hs (by unfold tilt; positivity : 0 ≤ tilt d) (active H)
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (TiltBO50.nonnegative hp _ _ _) ht m) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_sub,average,average,level,← mul_sum]
  have hh : (Fintype.card V:ℝ)*√(d:ℝ)^2=2*m := by rw [Real.sq_sqrt hd.le]; exact_mod_cast h
  have hc := cancel (Fintype.card V) m (tilt d) (√(d:ℝ)) (∑ i, (a ∘ g) i)
    (energy (a ∘ g)) (σ:=σ) H.data.hn (sqrt_pos.mpr hd) hh rfl
    (sum_nonneg fun _ _ => sq_nonneg _) he
  rw [Real.sq_sqrt hd.le] at hc
  exact exp_le_exp.mpr hc

end ScaleBS50
#print axioms ScaleBS50.evaluate
