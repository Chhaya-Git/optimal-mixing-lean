module
public import Sole59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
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

def piece (b : ℝ) (F : Space i t → V → ℝ) (x y v : V) (s : Space i t) :=
  if available i t s.val y then
    (if available i t s.val v then Star53.act b t v else 0) * (F s x)^2 else 0

def back (F : Space i t → V → ℝ) (x y v : V) (s : Space i t) :=
  sole y v s * (F s x)^2

lemma step (hb : 0 < b) (hs : Supported F) (hv : v ∈ G.nb y) (x : V) (s : Space i t) :
    piece b F x y v s ≤
      2 * grad F b x v s +
      2 * (Star53.act b t v * (A v s * back F x y v (toggle v s))) := by
  have a : 0 ≤ Star53.act b t v := (rate_pos hb _ _).le
  have hn : 0 ≤ 2 * grad F b x v s +
      2 * (Star53.act b t v * (A v s * back F x y v (toggle v s))) :=
    add_nonneg (mul_nonneg (by norm_num) (gnn hb _ _ _ _))
      (mul_nonneg (by norm_num) (mul_nonneg a (mul_nonneg (by unfold A;split <;> norm_num)
        (mul_nonneg (sole_nn _ _ _) (sq_nonneg _)))))
  by_cases ax : available i t s.val x
  case neg => simpa only [piece,hs s x ax,zero_pow (by decide : 2 ≠ 0),mul_zero,
    ite_self] using hn
  by_cases ay : available i t s.val y
  case neg => rw [piece,ite_eq_right ay]; exact hn
  by_cases av : available i t s.val v
  case neg => rw [piece,ite_eq_left ay,ite_eq_right av,zero_mul]; exact hn
  rw [piece,ite_eq_left ay,ite_eq_left av,grad,ite_eq_left ⟨ax,av⟩,
    A,ite_eq_left av,back,lone hv av ay]
  linarith only [mul_nonneg a (sq_nonneg (F s x - 2*F (toggle v s) x))]

lemma transport (hb : 0 < b) (hs : Supported F) (hv : v ∈ G.nb y) (x : V) :
    let μ := mass b i t
    mean μ (piece b F x y v) ≤
      2 * mean μ (grad F b x v) + 2 * mean μ (fun s => occ v s * back F x y v s) := by
  intro μ
  have a := mono (fun j => (pos hb j).le) (step hb hs hv x)
  rw [Star53.add,scalar,scalar,scalar,← insert_flip] at a
  exact a

end Trim59
