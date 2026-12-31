module
public import Corner59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

variable {D' : V → Finset V}

def pay (b : ℝ) (F : Space i t → V → ℝ) (s : Space i t) (x y : V) :=
  Star53.act b t x * (sumA b y s * F s x ^2)

def fee (b : ℝ) (F : Space i t → V → ℝ) (s : Space i t) (x y : V) :=
  share (available i t s.val x) (Star53.act b t x) (Star53.act b t y)
    (k G (Star53.act b t) (available i t s.val) y) (F s y)

lemma due (hb : 0 < b) (F : Space i t → V → ℝ) (s : Space i t) (x y : V) :
    0 ≤ fee b F s x y := by
  unfold fee share
  split
  · exact div_nonneg (mul_nonneg (mul_nonneg (rate_pos hb _ _).le
      (rate_pos hb _ _).le) (sq_nonneg _)) (k_nn G (fun v => rate_pos hb v t) _ _)
  exact le_rfl

lemma split (hb : 0 < b) (hs : Supported F) (hy : y ∈ G.nb x)
    (hh : 0 < h) (hz : 0 < z) (hu : h * Star53.act b t y ≤ z^2) (s : Space i t) :
    Star53.act b t x * Star53.act b t y * (-(F s x) * F s y) ≤
      z/2 * (pay b F s x y/h + fee b F s x y) := by
  have a : 0 ≤ sumA b y s := by
    unfold sumA
    exact ite_nonneg (k_nn G (fun v => rate_pos hb v t) _ _) le_rfl
  have c : 0 ≤ pay b F s x y :=
    mul_nonneg (rate_pos hb x t).le (mul_nonneg a (sq_nonneg _))
  have p := mul_nonneg (by positivity : 0 ≤ z/2)
    (add_nonneg (div_nonneg c hh.le) (due hb F s x y))
  by_cases ax : available i t s.val x
  case neg => rw [hs s x ax,neg_zero,zero_mul,mul_zero];exact p
  by_cases ay : available i t s.val y
  case neg => rw [hs s y ay,mul_zero,mul_zero];exact p
  rw [pay,sumA,ite_eq_left ay,fee,share,ite_eq_left ax,←mul_assoc _ _ (F s x ^2)]
  exact young (rate_pos hb x t).le (rate_pos hb y t) hz hh hu
    ((rate_pos hb x t).trans_le (k_ge (fun v => rate_pos hb v t) hy ax)) _ _

lemma receive (hb : 0 < b) (F : Space i t → V → ℝ) (s : Space i t)
    (sub : ∀ x, D' x ⊆ G.nb x) :
    ∑ x, ∑ y ∈ D' x, fee b F s x y ≤ energy (Star53.act b t) (F s) := by
  refine le_trans (b:=edges G (fee b F s)) (sum_le_sum fun x _ =>
    sum_le_sum_of_subset_of_nonneg (sub x) fun y _ _ => due hb _ _ _ _) ?_
  rw [←rev]
  exact sum_le_sum fun y _ => share_sum _ _ _ (rate_pos hb y t).le (F s y)

end Trim59
