module
public import Rate50

@[expose] public section

/-! Sum the four oriented cross products over the legal squares
for one pair of vertices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Forms50 Moment50 Cells50
open Rates49 (rate)
namespace Local50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t r q : LState G L}

def err (u : ℝ) (f : LState G L → ℝ) (x y : V) (s t r _q : LState G L) :=
  Scalar50.error (rate u x s) (rate u x r) (rate u y s) (f t - f s)

def defect (u : ℝ) (f : LState G L → ℝ) (x y : V) := total x y (err u f x y)

def cycle (u : ℝ) (f : LState G L → ℝ) (x y : V) (s t r q : LState G L) :=
  cross u f x y s t r + cross u f x y t s q +
    cross u f x y r q s + cross u f x y q r t

def agree (u : ℝ) (f : LState G L → ℝ) (x y : V) :=
  total x y (fun s t r _ => cross u f x y s t r)

def clash (u : ℝ) (f : LState G L → ℝ) (x y : V) :=
  ∑ s, ∑ t ∈ choices x s, ∑ r ∈ choices y s,
    if incompatible x y t r then cross u f x y s t r else 0

lemma product (u : ℝ) (f : LState G L → ℝ) (ne : x ≠ y) :
    (∑ s, site u f x s * site u f y s) = clash u f x y + agree u f x y := by
  refine Eq.trans ?_ (Cells50.split ne (cross u f x y))
  refine sum_congr rfl fun s _ => ?_
  rw [site,site,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by unfold cross; ring

lemma four (u : ℝ) (f : LState G L → ℝ) (h : valid x y s t r q) :
    inc u f x y s t r q / 8 ≤ cycle u f x y s t r q +
      5/2 * err u f x y s t r q + 2 * err u f y x s r t q := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2.1
  have d := h.2.2.2
  have eq : cycle u f x y s t r q =
      (rate u x r * (f q - f r) - rate u x s * (f t - f s)) *
      (rate u y t * (f q - f t) - rate u y s * (f r - f s)) := by
    unfold cycle cross
    rw [same_rate u a, same_rate u b, same_rate u c, same_rate u d]
    ring
  rw [eq]
  exact Scalar50.four (Rate50.pos _ _ _) (Rate50.pos _ _ _) (Rate50.pos _ _ _) (Rate50.pos _ _ _)
    (Rate50.twice u x b) (Rate50.twice u y a) (Rate50.twice u y (at_symm a))
    (Rate50.change u x b) (Rate50.change u y a) (by ring)

lemma cycle_sum (u : ℝ) (f : LState G L → ℝ) (x y : V) :
    total x y (cycle u f x y) = 4 * agree u f x y := by
  let b := fun (s t r _ : LState G L) => cross u f x y s t r
  have e₁ := first (x:=x) (y:=y) b
  have e₂ := next (x:=x) (y:=y) b
  have e₃ := next (x:=x) (y:=y) (fun s t r q => b t s q r)
  simp only [total, b] at e₁ e₂ e₃
  simp only [total,cycle,agree,sum_add_distrib]
  linarith only [e₁,e₂,e₃]

theorem pair (u : ℝ) (f : LState G L → ℝ) (x y : V) :
    total x y (inc u f x y) / 8 ≤ 4 * agree u f x y +
      5/2 * defect u f x y + 2 * defect u f y x := by
  rw [← cycle_sum, defect,defect,swap (x:=y)]
  simp only [total, sum_div, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ h => four u f (mem_filter.mp h).2

lemma defect_zero (u : ℝ) (f : LState G L → ℝ) (he : y ∉ G.nb x) :
    defect u f x y = 0 := by
  refine sum_eq_zero fun a ha => ?_
  have h := (mem_filter.mp ha).2.2.1
  have e : rate u x a.2.2.1 = rate u x a.1 := by
    rw [rate,rate,same h (fun e => he ((G.sym x y).mpr e))]
  rw [err,Scalar50.error,ite_eq_left e.symm]

lemma clash_zero (u : ℝ) (f : LState G L → ℝ) (he : y ∉ G.nb x) :
    clash u f x y = 0 := by simp [clash,incompatible,he]

end Local50
#print axioms Local50.product
#print axioms Local50.pair
#print axioms Local50.defect_zero
