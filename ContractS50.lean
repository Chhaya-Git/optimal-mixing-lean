module
public import GateS50

@[expose] public section

/-! Select several colours in one bounded test. Whenever the
selector is positive, the predicted count is at most one quarter
of the observed count. Thus the latter can be absorbed. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Fibre44 Copy50 Redraw48 Draw44
namespace ContractS50
set_option maxHeartbeats 2000000
variable {Ω C I B : Type*} [Fintype Ω] [Fintype C] [Fintype I] {a e : ℝ}

def select (p : Ω → C → ℝ) (Y : C → I → Ω → ℝ) (v : I) (s : Ω) :=
  ∑ i, p s i * Y i v s

variable (D : I → Ω → B) (p : Ω → C → ℝ) (Y : C → I → Ω → ℝ)
    (hu : ∀ v s, ∑ i, Y i v s ≤ 1) (hY : ∀ i v s, 0 ≤ Y i v s)
    (hp : ∀ s i, 0 ≤ p s i ∧ p s i ≤ 1)
    (hs : ∀ v s t, 0 < (redraw (D v)).P s t → ∀ i, p t i ≤ p s i + e)
    (hc : ∀ s i, 0 < p s i → ∑ v, expect (redraw (D v)) (Y i v) s ≤ (∑ v, Y i v s)/4)

include hu hY hp in
omit [Fintype Ω] [Fintype I] in
lemma unit (v : I) : unitTest (select p Y v) := fun s =>
  ⟨sum_nonneg fun i _ => mul_nonneg (hp s i).1 (hY i v s),
    (sum_le_sum fun i _ => mul_le_of_le_one_left (hY i v s) (hp s i).2).trans (hu v s)⟩

include hu hY hs in
omit [Fintype I] in
lemma row (he : 0 ≤ e) (v : I) (s : Ω) :
    expect (redraw (D v)) (select p Y v) s ≤
      (∑ i, p s i * expect (redraw (D v)) (Y i v) s) + e := by
  let X := redraw (D v)
  refine le_trans (b:=expect X (fun t => (∑ i, p s i * Y i v t) + e) s) ?_ ?_
  · refine sum_le_sum fun t _ => ?_
    rcases (X.nonneg s t).eq_or_lt with h|h
    · change X.P s t * _ ≤ X.P s t * _
      rw [← h,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs v s t h i) (hY i v t)).trans ?_
    simp only [add_mul,sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right he (hu v t))
  simp only [Draw44.expect,mul_add,sum_add_distrib,← sum_mul,X.stochastic,one_mul,mul_sum]
  refine add_le_add ?_ le_rfl
  rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_sum fun t _ => le_of_eq (mul_left_comm _ _ _)

include hu hY hp hs hc in
lemma predict (he : 0 ≤ e) (s : Ω) :
    (∑ v, expect (redraw (D v)) (select p Y v) s) ≤
      (∑ v, select p Y v s)/4 + Fintype.card I * e := by
  refine (sum_le_sum fun v _ => row D p Y hu hY hs he v s).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  unfold select
  rw [sum_comm,sum_comm (f:=fun v i => p s i * Y i v s),sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,← mul_sum,mul_div_assoc]
  rcases (hp s i).1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hc s i h) h.le

include hu hY hp hs hc in
theorem bound (he : 0 ≤ e) (J : Ω → Prop)
    (hl : ∀ s, J s → ∃ i, p s i = 1 ∧ a ≤ ∑ v, Y i v s) (F : Ω → ℝ) :
    a * part F J ≤ 4 * (Fintype.card I * e * normSq F + ∑ v, condVar (redraw (D v)) F) := by
  have h1 (s : Ω) : a * ind (J s) ≤ ∑ v, select p Y v s := by
    by_cases h : J s
    · rw [ind_pos h,mul_one]
      obtain ⟨i,hi,ha⟩ := hl s h
      refine ha.trans (sum_le_sum fun v _ => ?_)
      exact (show Y i v s = p s i * Y i v s by rw [hi,one_mul]).trans_le
        (single_le_sum (f:=fun j => p s j * Y j v s)
          (fun j _ => mul_nonneg (hp s j).1 (hY j v s)) (mem_univ i))
    rw [ind_neg h,mul_zero]
    exact sum_nonneg fun v _ => (unit p Y hu hY hp v s).1
  have h2 := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (h1 s) (sq_nonneg (F s))
  have h3 := sum_le_sum (s:=univ) fun v _ =>
    Copy50.transfer (D v) F (unit p Y hu hY hp v)
  have h4 := sum_le_sum (s:=univ) fun s _ =>
    mul_le_mul_of_nonneg_left (predict D p Y hu hY hp hs hc he s) (sq_nonneg (F s))
  rw [sum_comm,sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f:=fun v s =>
    F s^2 * expect (redraw (D v)) (select p Y v) s)] at h3
  simp only [mul_left_comm (F _^2) a,← mul_sum] at h2
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul] at h4
  simp only [← mul_sum] at h3
  unfold part normSq
  linarith only [h2,h3,h4]

end ContractS50
#print axioms ContractS50.bound
