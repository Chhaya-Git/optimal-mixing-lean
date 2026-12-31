module
public import Row58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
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

variable {e : Space i t → ℝ} {p r' : Space i t → V → ℝ} {W : V → V → ℝ}

variable {u : ℝ} {w' e' : V → Space i t → ℝ} {j : Space i t → ℝ}

def marks (b : ℝ) (F : Space i t → V → ℝ) (e' : V → Space i t → ℝ) (s : Space i t) :=
  ∑ x, e' x s * (Star53.act b t x * F s x ^ 2)

lemma rows (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hL' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L) (hs : Supported F)
    (hw : ∀ x, Allowed N b H x (w' x)) (he : ∀ x, Mark N x (e' x)) (hW : weightOK G W)
    (hr : ∀ x, Ratio N b x (w' x) p r')
    (hp : ∀ j x, p j x * r' j x = Star53.act b t x * (data F b).b j x)
    (h : ∀ x v, j v ≤ e' x v) :
    let μ := mass b i t
    mean μ (fun v => j v * Next57.norm2 r' v) ≤
      1025 * mean μ (marks b F e') +
      8*L*H * mean μ (fun v => ∑ x, Star53.act b t x * work F b W v x) := by
  intro μ
  have e := sum_le_sum (s:=univ) fun x _ =>
    row g hb hL hh hL' hl hs (hw x) (he x) hW (hr x) hp
  rw [sum_add_distrib,←mul_sum,←mul_sum,many,many,many] at e
  refine le_trans (mono (fun j => (pos hb j).le) fun v => ?_) e
  unfold Next57.norm2
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x v) (sq_nonneg _)

variable [Fintype C]
theorem cost (f : LState G S → ℝ) (u : ℝ) (i : C) (t : LState G S)
    {w' e' : V → Space i t → ℝ} {j : Space i t → ℝ} {p r' : Space i t → V → ℝ}
    (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hL' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L)
    (hw : ∀ x, Allowed N b H x (w' x)) (he : ∀ x, Mark N x (e' x)) (hW : weightOK G W)
    (hr : ∀ x, Ratio N b x (w' x) p r')
    (hp : ∀ j x, p j x * r' j x = Star53.act b t x * (data (value f u b i t) b).b j x)
    (h : ∀ x v, j v ≤ e' x v) :
    let μ := mass b i t
    mean μ (fun v => j v * Next57.norm2 r' v) ≤
      1025 * mean μ (marks b (value f u b i t) e') +
      8*L*H * mean μ (Diff f u b i t W) := by
  have v := rows g hb hL hh hL' hl (actual f u b i t) hw he (far_ok hW) hr hp h
  simp_rw [to_diff] at v
  exact v
#print axioms cost

end Raise58
