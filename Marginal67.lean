module
public import Exp67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t} {E T : Finset V}

def row (b : ℝ) (x : V) (s : Space i t) := ∑ y ∈ G.nb x, single b y s

theorem marginal (hb : 0 < b) (hl : L < 1) (ha : ∀ v, Star53.act b t v ≤ L)
    (hg : Tree G x) (hv : x ∉ s.val) (hx : x ∈ domain t i) :
    Star53.act b t x / (1+Star53.act b t x) * exp (-(row b x s / (1-L))) ≤ Local56.P b x s ∧
    Local56.P b x s ≤ Star53.act b t x * exp (-(row b x s)) := by
  have h (y : V) : 0 ≤ single b y s ∧ single b y s ≤ L :=
    bounded hb (ha y) (mem_singleton_self y) s
  have k := compare (fun y => single b y s) (fun y => (h y).1) (fun y => (h y).2) hl (G.nb x)
  have hn : 0 ≤ row b x s := sum_nonneg fun y _ => (h y).1
  have hu : exp (-(row b x s)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact sandwich (product hb hg hv hx) (rate_pos hb x t).le (exp_pos _).le
    k.1 k.2 (k.2.trans hu)

lemma upper (hb : 0 < b) (hl : L < 1) (ha : ∀ v, Star53.act b t v ≤ L)
    (hg : Tree G x) (s : Space i t) :
    Local56.P b x s ≤ L * exp (-(row b x s)) := by
  have he : 0 ≤ L := (rate_pos hb x t).le.trans (ha x)
  by_cases hx : x ∈ s.val
  · have hz : row b x s = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have hn : ¬possible y s := fun hp => hp.2 x ((G.sym x y).mp hy) hx
      rw [singleton hb,chance,ite_eq_right hn]
    rw [hz,neg_zero,exp_zero,mul_one]
    exact (bounded hb (ha x) (mem_insert_self x (G.nb x)) s).2
  by_cases hu : x ∈ domain t i
  · exact (marginal hb hl ha hg hx hu).2.trans
      (mul_le_mul_of_nonneg_right (ha x) (exp_pos _).le)
  have hz : Local56.P b x s = 0 := by
    have h0 : (A x : Space i t → ℝ) = fun _ => 0 := by funext j; simp [A,available,hu]
    change avg (mass b i t) (Local56.ext (ball G x)) (occ x) s = 0
    rw [birth hb (show x ∈ ball G x from mem_insert_self _ _),h0]
    simp [avg,mean]
  exact hz.le.trans (mul_nonneg he (exp_pos _).le)
#print axioms marginal
#print axioms upper

end Vacant67
