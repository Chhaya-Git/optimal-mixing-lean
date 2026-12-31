module
public import Corner57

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

lemma trivial_err (hs : Supported F) (b : ℝ) (D : Finset V) (r : Space i t)
    (w : ¬available i t r.val x) : err F b x D r = 0 := by simp [err,A,w,hs r x w]

lemma branch_avg (g : regular G N) (hy : y ∈ N.nb x) (hb : 0 < b)
    (hl : Star53.act b t x ≤ 1) (hs : Supported F) (s : Space i t) :
    let μ := mass b i t
    let D := area G x y
    avg μ (ext D) (cost N F b x y) s ≤ 6 * avg μ (ext D) (price F b x D) s := by
  intro μ D
  have h := g.2.1 x y hy
  have c : ∀ r : Space i t, ¬ available i t r.val x → cost N F b x y r = 0 :=
    fun r hr => by simp [cost,trivial_err hs b _ r hr]
  by_cases hx : x ∈ domain t i
  · have hc := zero hb hs x D s
    rw [cube b h hx _ (trivial_err hs b D) s] at hc
    have v := (mul_eq_zero.mp hc).resolve_left (positive hb D s).ne'
    have w := Cube.branch (Star53.act b t) (localF F b x D s)
      (fun v => (rate_pos hb v t).le) (sites x D s) (le_refl 1) v
    dsimp only [μ]
    rw [cube b h hx _ c,form h hx,mul_left_comm (6:ℝ)]
    exact mul_le_mul_of_nonneg_left ((corner_cost g hy hb hl F s).trans w) (positive hb D s).le
  have w : ∀ r : Space i t, ¬ available i t r.val x := fun _ e => hx e.1
  refine le_trans (b:=0) ?_ ?_
  · exact (sum_eq_zero (s:=univ) (f:=fun j => K μ (ext D) s j * cost N F b x y j)
      (fun j _ => by rw [c j (w j),mul_zero])).le
  exact mul_nonneg (by norm_num) (sum_nonneg fun j _ =>
    mul_nonneg (nn (pos hb) _ _ _) (sum_nonneg fun _ _ => gnn hb _ _ _ _))

theorem branch (g : regular G N) (hy : y ∈ N.nb x) (hb : 0 < b)
    (hl : Star53.act b t x ≤ 1) (hs : Supported F) :
    mean (mass b i t) (cost N F b x y) ≤ 6 * mean (mass b i t) (price F b x (area G x y)) := by
  have v := mono (fun j => (pos hb j).le) (branch_avg g hy hb hl hs)
  rw [scalar,preserve (pos hb),preserve (pos hb)] at v
  exact v

end Next57
