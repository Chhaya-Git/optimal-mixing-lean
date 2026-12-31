module
public import Parameters50Replay

@[expose] public section

/-! Count only the missing colours of a tested palette. The mean lower bound depends on the probability of a draw landing in that palette. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace PaletteQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open DrawO50 AvoidO50 EmptyO50
variable {w : C → ℝ}

def vacant (B : Finset C) (r : I → C) := B.filter fun i => noneAt i univ r
def short (B : Finset C) (k : ℕ) (r : I → C) := (vacant B r).card ≤ k
def hit (B : Finset C) (w : C → ℝ) := ∑ i ∈ B, w i
def mean (d q : ℕ) (b : ℝ) := (q:ℝ)*exp (-(d:ℝ)*b/((q:ℝ)-1))

omit [Fintype C] in
lemma test (s : ℝ) (B : Finset C) (r : I → C) :
    LaplaceO50.test s B r = exp (-s*(vacant B r).card) := by
  rw [mul_comm,exp_nat_mul,LaplaceO50.test,← prod_const]
  simp only [vacant,prod_filter,penalty]

lemma probability (h : Law w) (B : Finset C) : 0 ≤ hit B w ∧ hit B w ≤ 1 :=
  ⟨sum_nonneg fun _ _ => h.nonneg _,
    (sum_le_univ_sum_of_nonneg h.nonneg).trans_eq h.total⟩

lemma jensen (h : Law w) (hq : 1 < B.card) (d : ℕ) :
    (B.card:ℝ)*(1-hit B w/(B.card:ℝ))^d ≤ ∑ i ∈ B, (1-w i)^d := by
  cases d with
  | zero => simp
  | succ d =>
    have he := pow_sum_div_card_le_sum_pow (s:=B) (f:=fun i => 1-w i)
      (fun i _ => sub_nonneg.mpr (EmptyO50.le_one h i)) d
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at he
    refine le_trans (le_of_eq ?_) he
    have hp : 0 < (B.card:ℝ) := by positivity
    unfold hit
    rw [show 1-(∑ i ∈ B, w i)/(B.card:ℝ) = ((B.card:ℝ)-∑ i ∈ B, w i)/B.card by field_simp,
      div_pow,pow_succ (B.card:ℝ)]
    field_simp

lemma lower (h : Law w) (hq : 1 < B.card) (hb : hit B w ≤ b) (d : ℕ) :
    mean d B.card b ≤ ∑ i ∈ B, (1-w i)^d := by
  have hp : 1 < (B.card:ℝ) := by exact_mod_cast hq
  have hu : 0 < (B.card:ℝ)-1 := by linarith
  have hv : 0 < (B.card:ℝ) := by linarith
  obtain ⟨h₀,h₁⟩ := probability h B
  have he : exp (-(b/((B.card:ℝ)-1))) ≤ 1-hit B w/(B.card:ℝ) := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
      (sub_nonneg.mpr ((div_le_one hv).mpr (h₁.trans hp.le))))
    field_simp
    nlinarith [h₀.trans hb]
  rw [mean,show -(d:ℝ)*b/((B.card:ℝ)-1) = d*(-(b/((B.card:ℝ)-1))) by ring,exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he _) hv.le).trans
    (jensen h hq d)

end PaletteQ50
#print axioms PaletteQ50.lower
