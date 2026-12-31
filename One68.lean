module
public import Centre68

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

lemma tower_star (hb : 0 < b) (x : V) (s : Space i t) :
    avg (mass b i t) (star x) (single b x) s = Local56.P b x s := by
  refine tower (pos hb) ?_ (occ x) s
  exact fun j k e => out.mpr fun v hv =>
    out.mp e v (fun a => hv (singleton_subset_iff.mpr (mem_insert_self _ _) a))

variable {δ : ℝ}

theorem one (hb : 0 < b) (hl : 0 ≤ L) (hL : L ≤ 1/2)
    (hx : Star53.act b t x ≤ L) (hg : Tree G x) (f : Space i t → ℝ)
    {φ : Space i t → ℝ} (hφ : ∀ i, |φ i| ≤ 1)
    (ho : ∀ j k : Space i t, star x k = star x j → |φ k-φ j| ≤ δ) :
    mean (mass b i t) (fun j => single b x j*(test φ f j)^2) ≤
      2*mean (mass b i t) (fun j => Local56.P b x j*(test φ f j)^2) +
      8*L*mean (mass b i t) (sum_cost f b (ball G x)) +
      4*L*δ^2*mean (mass b i t) (fun j => f j^2) := by
  have e (j : Space i t) : 0 ≤ single b x j ∧ single b x j ≤ L :=
    bounded hb hx (mem_singleton_self x) j
  have k := average_switch (pos hb) hl (fun j => (e j).1) (fun j => (e j).2) f
    hφ (D:=star x) ho
  simp_rw [tower_star hb] at k
  have y := mono (fun j => (pos hb j).le) (tree_gap hb (hx.trans hL) hg f)
  rw [scalar,preserve (pos hb)] at y
  linarith only [k,mul_le_mul_of_nonneg_left y hl]
#print axioms one

end Smooth68
