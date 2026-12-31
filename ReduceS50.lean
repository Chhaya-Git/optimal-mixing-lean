module
public import SelectS50

@[expose] public section

/-! The short-user hypothesis can be removed at the price of a
coarser threshold for the count of all short lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace ReduceS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

open RowS50 SparseS50 SelectS50

def Data (P ℓ : ℝ) (x : V) (s : LState G L) := coarse P ℓ s ∧ Seen ℓ x s

def ordinary (G : Network V) (L : V → Finset C) (P ℓ : ℝ) (x : V) :=
  mass (fun s : LState G L => ¬Data P ℓ x s) ≤ 1/128 * Fintype.card (LState G L)

def weighted (u P ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (Rates49.field (x:=x) (i:=i) u f) (fun s => ¬Data P ℓ x s)

omit [Fintype C] in
lemma few_of_fine (hl : 1 ≤ ℓ) (s : LState G L) (hf : few R ℓ s) : HighU50.Few R ℓ s := by
  intro i
  refine (mul_le_mul_of_nonneg_left (hf i) (exp_pos ℓ).le).trans ?_
  rw [beta,← div_div,mul_div_assoc',mul_div_cancel₀ _ (exp_pos ℓ).ne']
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
    (le_self_pow₀ hl (by decide : 4 ≠ 0))

lemma data (hl : 1 ≤ ℓ) (hpr : P ≤ R) (x : V) (s : LState G L)
    (h : Data P ℓ x s) (he : ¬exception P R ℓ s) : TestU50.Data R ℓ x s := by
  refine ⟨?_,h.2,few_of_fine hl _ (of_not_not fun e => he ⟨h.1,e⟩)⟩
  have hp : 0 < ℓ := by linarith
  have hm : mass (small R ℓ s) ≤ mass (small P ℓ s) := by
    refine sum_le_sum fun y _ => ?_
    by_cases hr : small R ℓ s y
    · have ht : small P ℓ s y := lt_of_le_of_lt (div_le_div_of_nonneg_right hpr hp.le) hr
      rw [ind_pos hr,ind_pos ht]
    rw [ind_neg hr]
    exact ind_nonneg _
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact (hm.trans h.1).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (pow_le_pow_right₀ hl (by decide : 6 ≤ 16)))

lemma split (hl : 1 ≤ ℓ) (hpr : P ≤ R) (x : V) (F : LState G L → ℝ) :
    part F (fun s => ¬TestU50.Data R ℓ x s) ≤
      part F (fun s => ¬Data P ℓ x s) + part F (exception P R ℓ) := by
  rw [part,part,part,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases h : Data P ℓ x s
  · by_cases he : exception P R ℓ s
    · rw [ind_pos he]
      exact ((Copy50.indicator _ _).2).trans (le_add_of_nonneg_left (ind_nonneg _))
    rw [ind_neg (not_not.mpr (data hl hpr x s h he))]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [ind_pos h]
  exact ((Copy50.indicator _ _).2).trans (le_add_of_nonneg_right (ind_nonneg _))

variable (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hi : Classes A ℓ)
include H hP hpr hr hc h hb hn hi

theorem test (x : V) (F : LState G L → ℝ) :
    beta V ℓ * part F (fun s => ¬TestU50.Data R ℓ x s) ≤
      beta V ℓ * (part F (fun s => ¬Data P ℓ x s) + normSq F/512) +
      4 * exp ℓ * CostU50.cost x F := by
  have ha := (MarginS50.values H.min hn).1
  linarith only [mul_le_mul_of_nonneg_left (split (by linarith [H.min] : 1 ≤ ℓ) hpr x F) ha.le,
    SelectS50.bound H hP hpr hr hc h hb hn hi x F]

theorem unmarked (x : V) (he : ordinary G L P ℓ x) : ReduceU50.ordinary G L R ℓ x := by
  have ht := test H hP hpr hr hc h hb hn hi x (fun _ => 1)
  rw [CostU50.constant,mul_zero,add_zero] at ht
  have hp := le_of_mul_le_mul_left ht (MarginS50.values H.min hn).1
  simp only [part,one_pow,one_mul,normSq,sum_const,card_univ,nsmul_eq_mul,mul_one] at hp
  unfold ordinary mass at he
  unfold ReduceU50.ordinary mass
  linarith only [he,hp,Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L))]

theorem aggregate (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    {u : ℝ} (hu : 1 ≤ u) (f : LState G L → ℝ) :
    beta V ℓ * ReduceU50.weighted u R ℓ f ≤
      beta V ℓ * (weighted u P ℓ f + Rates49.energy u f /512) +
      4 * exp ℓ * (2*u * Derivative49.form u f (fun _ _ => 1)) := by
  have ht := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    (test (Moves49.frame H hban x i) hP hpr hr hc h hb hn hi x (Rates49.field u f)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (CostU50.field hu (Rates49.field (x:=x) (i:=i) u f)) (by positivity)))
  simp only [sum_add_distrib,← mul_sum,← sum_div,Rates49.total] at ht
  simp only [Derivative49.form,one_mul]
  exact ht

end ReduceS50
#print axioms ReduceS50.test
#print axioms ReduceS50.unmarked
#print axioms ReduceS50.aggregate
