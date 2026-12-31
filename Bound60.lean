module
public import Factor60

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Weight60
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

open Raise58

theorem upper (g : regular G N) (hb : 0 < b) (hy : y ∈ N.nb x) (s : Space i t) :
    P b y s ≤ Star53.act b t y * prob b x y s := by
  have e : P b y s = Star53.act b t y * avg (mass b i t) (star y) (A y) s :=
    birth hb (mem_insert_self _ _) s
  rw [e,prob]
  apply mul_le_mul_of_nonneg_left _ (rate_pos hb _ _).le
  by_cases h : y ∈ domain t i
  case neg =>
    have v : A (i:=i) (t:=t) y = fun _ => 0 := by
      funext j
      exact ite_eq_right (fun a => h a.1)
    rw [ite_eq_right h,v,avg,constant (stoch (pos hb) _ _)]
  rw [ite_eq_left h]
  let D := sites x (area G x y) s
  have z : 0 < Cube.Z (Star53.act b t) D :=
    zero_lt_one.trans_le (Cube.normalization _ (fun v => (rate_pos hb v t).le) _)
  refine le_trans (b:=avg (mass b i t) (star y) (clear (insert y D)) s) ?_ ?_
  · refine mono (nn (pos hb) _ _) fun j => ?_
    by_cases a : available i t j.val y
    · have c : ∀ v ∈ insert y D, v ∉ j.val := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · exact a.2.1
        exact a.2.2 v (location g hy (mem_filter.mp hv).1).1
      simp only [A,clear,ite_eq_left a,ite_eq_left c,le_refl]
    rw [A,ite_eq_right a]
    exact (clear_range _ _).1
  rw [←one_div,le_div_iff₀' z]
  exact branch g hb hy (Finset.Subset.refl D)

theorem sum_bound (g : regular G N) (hb : 0 < b) (x : V) (s : Space i t) :
    ∑ y ∈ N.nb x, P b y s ≤ M N b x s :=
  sum_le_sum fun _ hy => upper g hb hy s

end Weight60
