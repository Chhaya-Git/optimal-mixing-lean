module
public import Integrate58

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

lemma collected (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hu' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L)
    (hs : Supported F) (hw : Sees G N x w) (hn : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ H)
    {W : V → V → ℝ} (hW : weightOK G W) :
    let μ := mass b i t
    mean μ (fun j => w j * (M N b x j * Y N b x F j)) ≤
      4 * mean μ (fun j => w j * (B N b x j * Y N b x F j)) +
      4*L*H * mean μ (fun j => work F b W j x) := by
  intro μ
  have p := sum_le_sum (s:=N.nb x) (fun y hy =>
    change_one g hy hb ((hl y).trans hu') (hl y) hs hw hn hu)
  rw [sum_add_distrib,← mul_sum,← mul_sum,many,many,many] at p
  simp only [← mul_sum,← sum_mul] at p
  exact p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mono (fun j => (pos hb j).le) (fun j => sum_price g hb hW F j x)) (by positivity)))

lemma squash (hb : 0 < b) (N : Network V) (x : V) (F : Space i t → V → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hl : ∀ j, w j ≤ 1 + M N b x j) (j : Space i t) :
    4 * (w j * (B N b x j * Y N b x F j)) ≤
      (1/2)*(w j * (M N b x j * Y N b x F j)) + 512 * (F j x)^2 := by
  unfold Y
  linarith only [mul_le_mul_of_nonneg_right (absorb (B_nn hb N x j) (hn j) (hl j))
    (sq_nonneg (F j x))]

end Raise58
