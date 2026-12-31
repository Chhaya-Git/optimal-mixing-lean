module
public import List49

@[expose] public section

/-! The generator on a proper list-colouring space, its two moments
and its weighted pair form. The counting convention is that of List49. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49
namespace Forms50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t : LState G L}

def site (u : ℝ) (f : LState G L → ℝ) (x : V) (s : LState G L) :=
  ∑ t ∈ choices x s, rate u x s * (f s - f t)

def gen (u : ℝ) (f : LState G L → ℝ) (s : LState G L) := ∑ x, site u f x s

def weighted (u : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) :=
  ∑ s, ∑ x, ∑ y, w x y * (site u f x s * site u f y s)

def second (u : ℝ) (f : LState G L → ℝ) := ∑ s, gen u f s ^ 2

lemma same_rate (u : ℝ) (h : atSite x s t) : rate u x t = rate u x s := by
  rw [rate, rate, same h (G.loopless _)]

lemma same_set (h : atSite x s t) : choices x t = choices x s := by
  ext r
  rw [mem_choices,mem_choices]
  exact ⟨fun e v hv => (e v hv).trans (h v hv),
    fun e v hv => (e v hv).trans (h v hv).symm⟩

lemma diff (u : ℝ) (f : LState G L → ℝ) (h : atSite x s t) :
    site u f x s - site u f x t = ((act L s x).card : ℝ) * rate u x s * (f s - f t) := by
  rw [site,site,same_rate u h,same_set h,← sum_sub_distrib]
  simp only [← mul_sub, sub_sub_sub_cancel_right,sum_const,nsmul_eq_mul,Moves49.card,mul_assoc]

lemma by_parts (u : ℝ) (f g : LState G L → ℝ) (x : V) :
    2 * (∑ s, g s * site u f x s) =
      ∑ s, ∑ t ∈ choices x s, (g t - g s) * (rate u x s * (f t - f s)) := by
  conv_lhs => arg 2; arg 2; ext s; rw [site,mul_sum]
  have e := reversal x (fun s t => g s * (rate u x s * (f s - f t)))
  rw [two_mul]
  conv_lhs => arg 1; rw [e]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [same_rate u ((mem_choices _ _ _).mp ht)]
  ring

theorem first_moment (u : ℝ) (f : LState G L → ℝ) :
    energy u f = 2 * ∑ s, f s * gen u f s := by
  unfold energy gen
  conv_rhs => arg 2; arg 2; ext s; rw [mul_sum]
  rw [sum_comm, sum_comm (f:=fun s x => f s * site u f x s), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [by_parts]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem diagonal_eq (u : ℝ) (f : LState G L → ℝ) :
    diagonal u f = 2 * ∑ x, ∑ s, (site u f x s)^2 := by
  rw [diagonal, sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sq (site u f x _)]
  rw [by_parts u f (site u f x)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t ht => ?_
  rw [← neg_sub (site u f x s), diff u f ((mem_choices _ _ _).mp ht)]
  ring

lemma pair_sum (u : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) :
    weighted u f w = ∑ x, ∑ y, w x y * ∑ s, site u f x s * site u f y s := by
  unfold weighted
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

lemma full (u : ℝ) (f : LState G L → ℝ) :
    weighted u f (fun _ _ => 1) = second u f := by
  simp only [weighted, second, gen, sq, one_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  simp only [mul_sum]

end Forms50
#print axioms Forms50.first_moment
#print axioms Forms50.diagonal_eq
#print axioms Forms50.full
