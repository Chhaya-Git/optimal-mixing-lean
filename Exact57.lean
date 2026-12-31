module
public import Inc57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

def far (G : Network V) (w : V → V → ℝ) (x v : V) :=
  if v ∈ G.nb x then 0 else w x v

omit [Fintype V] in
lemma far_ok {w : V → V → ℝ} (hw : weightOK G w) : weightOK G (far G w) :=
  ⟨fun x j => ite_nonneg le_rfl (hw.1 x j),
    fun x y hy j hj e => by rw [far,ite_eq_right e]; exact hw.2 x y hy j hj e⟩

variable [Fintype C]
lemma to_diff (f : LState G S → ℝ) (u b : ℝ) (i : C) (t : LState G S)
    (w : V → V → ℝ) (j : Space i t) :
    ∑ x, Star53.act b t x * work (value f u b i t) b (far G w) j x =
      Diff f u b i t w j := by
  unfold Diff work
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : v ∈ G.nb x
  · rw [far,ite_eq_left e,jump,ite_eq_right (fun z => z.1 e)]
    ring
  rw [far,ite_eq_right e]
  by_cases a : available i t j.val x ∧ available i t j.val v
  · rw [grad,ite_eq_left a,jump,ite_eq_left ⟨e,a⟩,value,value,push a.2]
    ring
  rw [grad,ite_eq_right a,jump,ite_eq_right (fun v => a v.2)]
  ring

theorem residual (f : LState G S → ℝ) (u : ℝ) (i : C) (t : LState G S)
    (g : regular G N) (hb : 0 < b) {w : V → V → ℝ} (hw : weightOK G w)
    (hl : ∀ x, Star53.act b t x ≤ 1) :
    let μ := mass b i t
    mean μ (I (data (value f u b i t) b) (Star53.act b t) N) ≤
      6 * mean μ (Diff f u b i t w) := by
  have v := all g hb (far_ok hw) (actual f u b i t) hl
  simp_rw [to_diff] at v
  exact v
#print axioms Next57.residual

end Next57
