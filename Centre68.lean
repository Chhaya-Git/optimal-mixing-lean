module
public import Centres68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}

theorem join (hb : 0 < b) (hl : Star53.act b t x ≤ 1/2)
    (f : Space i t → ℝ) (s : Space i t) (c : ℝ) :
    avg (mass b i t) (star x) (fun j => (f j - c)^2) s ≤
      2*avg (mass b i t) (star x) (cost f b x) s +
      2*avg (mass b i t) (star x) (absent x (fun j => (f j - c)^2)) s := by
  let μ := mass b i t
  let a := Star53.act b t x
  let g := fun j => (f j-c)^2
  have h : avg μ (star x) g s = avg μ (star x) (absent x g) s +
      avg μ (star x) (fun j => occ x j*g j) s := by
    unfold avg
    rw [← Star53.add]
    apply congrArg
    funext j
    by_cases v : x ∈ j.val <;> simp [occ,absent,v]
  have v : avg μ (star x) (fun j => occ x j*g j) s =
      a * avg μ (star x) (fun j => A x j * g (toggle x j)) s :=
    insert_avg g hb (mem_insert_self x (G.nb x)) s
  have e (j : Space i t) : a*(A x j*g (toggle x j)) ≤ 2*cost f b x j+absent x g j := by
    by_cases w : available i t j.val x
    · simp only [A,w,ite_true,one_mul,absent,w.2.1,ite_false,cost,g]
      have hn : 0 ≤ a := (rate_pos hb x t).le
      have ha : a ≤ 1/2 := hl
      change _ ≤ 2*(a*_)+_
      linarith only [mul_nonneg hn (sq_nonneg (f (toggle x j)+c-2*f j)),
        mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (f j-c))]
    simp only [A,cost,w,ite_false,zero_mul,mul_zero,zero_add]
    unfold absent g; split <;> first | exact le_rfl | exact sq_nonneg _
  have q := mono (nn (pos hb) (star x) s) e
  rw [scalar,Star53.add,scalar] at q
  change avg μ (star x) g s ≤ 2*avg μ (star x) (cost f b x) s + 2*avg μ (star x) (absent x g) s
  rw [h,v]
  unfold avg μ a at *
  linarith only [q]

theorem tree_gap (hb : 0 < b) (hl : Star53.act b t x ≤ 1/2)
    (hg : Tree G x) (f : Space i t → ℝ) (s : Space i t) :
    fluct (K (mass b i t) (star x) s) f ≤
      2*avg (mass b i t) (star x) (sum_cost f b (ball G x)) s := by
  obtain ⟨c,h⟩ := at_zero hb hg f s
  refine (predict (stoch (pos hb) _ _) f c).trans ((join hb hl f s c).trans ?_)
  have e : sum_cost f b (ball G x) = fun j => cost f b x j + sum_cost f b (G.nb x) j := by
    funext j;exact sum_insert (G.loopless x)
  rw [e]
  unfold avg at *
  rw [Star53.add]
  linarith only [h]
#print axioms tree_gap

end Smooth68
