module
public import Pull50

@[expose] public section

/-! A single test for a large prediction in some colour. The
selection is made at the endpoint. The total observed count is
bounded using the deterministic bound on a colour class. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48 Copy50 Fibre44 Forecast50
open Draw44 (expect)
namespace Select50
set_option maxHeartbeats 2000000
variable {Ω B I C : Type*} [Fintype Ω] [Fintype I] [Fintype C] {a b e : ℝ}

def apply (A D : Ω → B) (Y : Ω → ℝ) := expect (redraw D) (expect (redraw A) Y)

lemma comm (A D : Ω → B) (Y : C → Ω → ℝ) (s : Ω) :
    ∑ i, apply A D (Y i) s = apply A D (fun t => ∑ i, Y i t) s := by
  simp only [apply,Draw44.expect,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable (A D : I → Ω → B) (Y : C → I → Ω → Prop)

def large (a : ℝ) (s : Ω) := ∃ i, a ≤ prediction A D (Y i) s

def selected (a : ℝ) (v : I) (s : Ω) :=
  ∑ i, if a/2 ≤ prediction A D (Y i) s then ind (Y i v s) else 0

variable (hr : ∀ v s, ∑ i, ind (Y i v s) ≤ 1)
    (hc : ∀ i s, ∑ v, ind (Y i v s) ≤ b)
    (hs : ∀ i, Stable A D (Y i) e)

include hr in
lemma bounded (a : ℝ) (v : I) : unitTest (selected A D Y a v) := by
  intro s
  constructor
  · exact sum_nonneg fun i _ => by split_ifs; exact ind_nonneg _; exact le_rfl
  refine le_trans (sum_le_sum fun i _ => ?_) (hr v s)
  split_ifs
  · exact le_rfl
  exact ind_nonneg _

include hr in
lemma total (s : Ω) : ∑ i, prediction A D (Y i) s ≤ Fintype.card I := by
  unfold prediction
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun v _ => ?_).trans_eq (by simp)
  rw [show (∑ i, pair (A v) (D v) (Y i v) s) =
    apply (A v) (D v) (fun t => ∑ i, ind (Y i v t)) s from
    comm _ _ (fun i t => ind (Y i v t)) s]
  exact (unit _ (unit _ (show unitTest (fun t => ∑ i, ind (Y i v t)) from
    fun t => ⟨sum_nonneg fun _ _ => ind_nonneg _,hr v t⟩)) s).2

include hr hc in
lemma count (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Ω) :
    a * (∑ v, selected A D Y a v s) ≤ 2*b * Fintype.card I := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total A D Y hr s) (by positivity : 0 ≤ 2*b))
  unfold selected
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hn : 0 ≤ prediction A D (Y i) s := sum_nonneg fun v _ =>
    (unit _ (unit _ (indicator (Y i v))) s).1
  by_cases h : a/2 ≤ prediction A D (Y i) s
  · simp only [h,ite_true]
    linarith only [mul_le_mul_of_nonneg_left (hc i s) ha,mul_le_mul_of_nonneg_left h hb]
  simp only [h,ite_false,sum_const_zero,mul_zero]
  positivity

include hs hr in
lemma lower (he : 2*e ≤ a) (s : Ω) :
    a * ind (large A D Y a s) ≤ ∑ v, apply (A v) (D v) (selected A D Y a v) s := by
  by_cases h : large A D Y a s
  · rw [ind_pos h,mul_one]
    obtain ⟨i,hi⟩ := h
    refine hi.trans (sum_le_sum fun v _ => ?_)
    refine sum_le_sum fun r _ => ?_
    rcases ((redraw (D v)).nonneg s r).eq_or_lt with hr'|hr'
    · rw [← hr',zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hr'.le
    rcases ((redraw (A v)).nonneg r t).eq_or_lt with ht|ht
    · rw [← ht,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    let f j := if a/2 ≤ prediction A D (Y j) t then ind (Y j v t) else 0
    have hf (j : C) : 0 ≤ f j := by unfold f; split_ifs; exact ind_nonneg _; exact le_rfl
    refine le_trans ?_ (single_le_sum (f:=f) (fun j _ => hf j) (mem_univ i))
    exact le_of_eq (ite_eq_left (show a/2 ≤ prediction A D (Y i) t by
      linarith only [hi,he,hs i v s r t hr' ht])).symm
  rw [ind_neg h,mul_zero]
  exact sum_nonneg fun v _ => (unit _ (unit _ (bounded A D Y hr a v)) s).1

include hr hc hs in
theorem bound (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 2*e ≤ a) (F : Ω → ℝ) :
    a^2 * part F (large A D Y a) ≤ 8*b * Fintype.card I * normSq F +
      a * (6 * (∑ v, condVar (redraw (A v)) F) + 3 * ∑ v, condVar (redraw (D v)) F) := by
  have h1 : a * part F (large A D Y a) ≤
      ∑ v, ∑ s, F s^2 * apply (A v) (D v) (selected A D Y a v) s := by
    rw [sum_comm,part,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_left_comm,← mul_sum]
    exact mul_le_mul_of_nonneg_left (lower A D Y hr hs he s) (sq_nonneg _)
  have h2 : a * (∑ v, ∑ s, F s^2 * selected A D Y a v s) ≤
      2*b * Fintype.card I * normSq F := by
    rw [sum_comm,normSq,mul_sum,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum,mul_left_comm,mul_comm (2*b*_)]
    exact mul_le_mul_of_nonneg_left (count A D Y hr hc ha hb s) (sq_nonneg _)
  have h3 := sum_le_sum (s:=univ) fun v _ => Pull50.pair (A v) (D v) F
    (bounded A D Y hr a v)
  simp only [sum_add_distrib,← mul_sum] at h3
  unfold apply at h1
  linarith only [h2,mul_le_mul_of_nonneg_left (h1.trans h3) ha]

end Select50
#print axioms Select50.count
#print axioms Select50.lower
#print axioms Select50.bound
