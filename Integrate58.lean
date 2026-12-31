module
public import Chance58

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

def Sees (G N : Network V) (x : V) (w : Space i t → ℝ) :=
  ∀ y ∈ N.nb x, reads (ext (area G x y)) w

lemma weigh {Ω A : Type*} [Fintype Ω] {μ : Ω → ℝ} {p : Ω → A} {w : Ω → ℝ}
    (h : ∀ i, 0 < μ i) (hw : reads p w) (f : Ω → ℝ) :
    mean μ (fun i => w i * avg μ p f i) = mean μ (fun i => w i * f i) :=
  Local56.project h hw f

lemma change_one (g : regular G N) (hy : y ∈ N.nb x)
    (hb : 0 < b) (hl : Star53.act b t y ≤ 1) (hL : Star53.act b t y ≤ L)
    (hs : Supported F) (hw : Sees G N x w) (hn : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ H) :
    let μ := mass b i t
    let a := Star53.act b t y
    mean μ (fun j => w j * ((a * prob b x y j) * Y N b x F j)) ≤
      4 * mean μ (fun j => w j * ((a * other x y j) * Y N b x F j)) +
      4*L*H * mean μ (price F b x (area G x y)) := by
  intro μ a
  have ha : 0 ≤ a := (rate_pos hb _ _).le
  have hv : reads (ext (area G x y)) (fun j => w j * prob b x y j) :=
    fun j k e => congrArg₂ (· * ·) (hw y hy j k e) (prob_known b x y j k e)
  have m := mono (fun j => (pos hb (i:=i) (t:=t) j).le) (fun j =>
    mul_le_mul_of_nonneg_left (at_branch g hy hb hl hs j) (hn j))
  simp only [mul_add,mul_left_comm (w _) (4:ℝ),Star53.add,scalar,← mul_assoc (w _) (prob _ _ _ _)] at m
  rw [weigh (pos hb) hv,weigh (pos hb) (hw y hy),weigh (pos hb) (hw y hy)] at m
  have v := mono (fun j => (pos hb (i:=i) (t:=t) j).le) fun j =>
    mul_le_mul_of_nonneg_right (hu j)
      (show 0 ≤ price F b x (area G x y) j from sum_nonneg fun v _ => gnn hb _ _ _ _)
  rw [scalar] at v
  simp only [mul_assoc,mul_left_comm (w _) a,scalar]
  simp only [mul_assoc] at m
  have z : Space i t := ⟨∅,empty_subset _,fun x hx => False.elim (notMem_empty x hx)⟩
  have h0 := (hn z).trans (hu z)
  have he : 0 ≤ mean μ (price F b x (area G x y)) := sum_nonneg fun j _ =>
    mul_nonneg (pos hb _).le (sum_nonneg fun _ _ => gnn hb _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left m ha,mul_le_mul_of_nonneg_left v ha,
    mul_le_mul_of_nonneg_right hL (mul_nonneg h0 he)]

end Raise58
