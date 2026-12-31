module
public import Record60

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

def row (N : Network V) (p : V → ℝ) (x : V) :=
  p x ^2 * ∑ y ∈ N.nb x, p y ^ 2

/-- The input to the spatial estimate. -/
def Profile (N : Network V) (L H : ℝ) (K p : V → ℝ) :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, p x ^2 ≤ L) ∧ (∀ x, row N p x ≤ L) ∧
    ∀ x, H ≤ K x → p x ^2 * H ≤ L ∧ row N p x * H ≤ L

theorem profile (hb : 0 < b) (hl : 0 < L) (h : 1 ≤ H) (g : regular G N)
    (hu : ∀ x, Star53.act b t x ≤ L) (s : Space i t) :
    Profile N L H (fun x => M N b x s) (wt N b L H s) := by
  have a : 0 ≤ H := zero_le_one.trans h
  have bnd (x : V) := (below hb hl h N x s).trans (show P b x s ≤ L from
      (bounded hb (hu x) (mem_insert_self _ _) s).2)
  have nn (x : V) : 0 ≤ row N (wt N b L H s) x :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨fun x => Real.sqrt_nonneg _,bnd,fun x =>
    (le_mul_of_one_le_right (nn x) (one hb h N x s)).trans (small hb hl h g x s),?_⟩
  intro x hx
  have c : boost N b H x s = H := min_eq_right (by linarith)
  have d := damped hb hl h N x s
  have m := small hb hl h g x s
  rw [c] at d m
  refine ⟨?_,m⟩
  rw [←mul_assoc] at d
  exact (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) a) (h.trans hx)).trans d

def Spectral (N : Network V) (L H d : ℝ) (K : V → ℝ) :=
  ∀ p, Profile N L H K p →
    ∀ f, -d * (∑ x, f x ^ 2) ≤ Star53.Q (adj N p) f

end Weight60
