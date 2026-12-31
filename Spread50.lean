module
public import RootFlow50

@[expose] public section

/-! From the mean price of a child to a bound for almost every
row of the free graph. The centred estimate is ambient. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace Spread50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G A : Network V} {ℓ d q n : ℝ}

lemma growth (h : 10^36 ≤ ℓ) : ℓ^1024 ≤ exp ℓ := by
  have he := pow_le_pow_left₀ (by positivity) (Scale49.wide h) 2
  rw [← pow_mul,← pow_mul,sq_sqrt (exp_pos _).le] at he
  exact he

lemma decays (h : 10^36 ≤ ℓ) : exp (-ℓ/30) ≤ 1/(1024*ℓ^10) := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 : ℓ^11 ≤ exp (ℓ/30) := by
    apply le_of_pow_le_pow_left₀ (by decide : (30:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul,← Real.exp_nat_mul,show (↑(30:ℕ):ℝ)*(ℓ/30) = ℓ by norm_num; ring]
    exact (pow_le_pow_right₀ h1 (by decide : 11*30 ≤ 1024)).trans (growth h)
  rw [neg_div,Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ h2)
  linarith only [mul_le_mul_of_nonneg_right (show 1024 ≤ ℓ by linarith)
    (by positivity : 0 ≤ ℓ^10)]

lemma slack (h : 10^36 ≤ ℓ) (hn : 0 ≤ n) :
    (20000*ℓ)^2 * (100 * exp ℓ * (n * (3*ℓ)^2)) ≤
      ((n/ℓ^10)/1024) * (exp ℓ)^2 := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 : ℓ^15 ≤ exp ℓ :=
    (pow_le_pow_right₀ h1 (by decide : 15 ≤ 1024)).trans (growth h)
  have h3 := mul_le_mul_of_nonneg_right
    (show 400000000000000 ≤ ℓ by linarith) (show 0 ≤ ℓ^14 by positivity)
  have h4 : 368640000000000 * ℓ^14 ≤ exp ℓ := by
    linarith only [h2,h3,show 0 ≤ ℓ^14 by positivity]
  field_simp
  linarith only [h4, mul_le_mul_of_nonneg_left h4 hn]

def high (G : Network V) (q : ℝ) (w : V → ℝ) (v : V) :=
  q/10000 < ∑ y ∈ G.nb v, w y

theorem concentration (h : 10^36 ≤ ℓ) (hq : exp ℓ ≤ q*ℓ)
    (hs : ∀ v, G.nb v ⊆ A.nb v) (hb : Centred45.residual A (exp ℓ))
    (w : V → ℝ) (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 3*ℓ)
    (hm : 20000*ℓ * (∑ y, w y) ≤ Fintype.card V) :
    mass (high G q w) ≤ Stable50.τ V ℓ / 1024 := by
  have h1 : 1 ≤ ℓ := by linarith
  let d := exp ℓ
  let n := (Fintype.card V:ℝ)
  let c := d/n * ∑ v, w v
  have hd : 0 < d := exp_pos _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc : 20000*ℓ*c ≤ d := by
    by_cases he : n = 0
    · simpa [c,he] using hd.le
    unfold c
    have hp : 0 < n := lt_of_le_of_ne hn (Ne.symm he)
    field_simp
    linarith only [hm]
  let z v := (∑ y ∈ A.nb v, w y)-c
  have hz (v : V) : ind (high G q w v) * d^2 ≤ (20000*ℓ)^2 * z v ^ 2 := by
    by_cases he : high G q w v
    · rw [ind_pos he,one_mul,← mul_pow]
      apply pow_le_pow_left₀ hd.le _ 2
      have ha := (le_of_lt he).trans (sum_le_sum_of_subset_of_nonneg (hs v)
        (fun y _ _ => (hw y).1))
      unfold z
      linarith only [hq,hc,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ ℓ)]
    rw [ind_neg he,zero_mul]
    positivity
  have hh : ∑ v, w v ^ 2 ≤ n * (3*ℓ)^2 := by
    refine (sum_le_sum fun y _ => pow_le_pow_left₀ (hw y).1 (hw y).2 2).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [mass,sum_mul]
  refine (sum_le_sum fun v _ => hz v).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((hb w).trans (mul_le_mul_of_nonneg_left hh
    (by positivity))) (sq_nonneg _)).trans (slack h hn)

end Spread50
#print axioms Spread50.concentration
