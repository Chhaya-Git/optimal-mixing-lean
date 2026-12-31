module
public import Mask58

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

theorem row (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hL' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L) (hs : Supported F)
    (hw : Allowed N b H x w) (he : Mark N x e) (hW : weightOK G W)
    (hr : Ratio N b x w p r')
    (hp : ∀ j x, p j x * r' j x = Star53.act b t x * (data F b).b j x) :
    let μ := mass b i t
    let a := Star53.act b t x
    mean μ (fun j => e j * r' j x ^2) ≤
      1025 * mean μ (fun j => e j * (a * F j x ^ 2)) +
      8*L*H * mean μ (fun j => a * work F b W j x) := by
  intro μ a
  have k : reads (star x) (fun j => e j * multiplier N b x w j) := by
    intro j r v
    simp only [multiplier,he.1 j r v,hw.1 j r v,M_known N b x j r v,B_known g b x j r v]
  have h := local_bound g hb (fun y => (hl y).trans hL') hs hw hr hp
  calc
    _ ≤ mean μ (fun j => a * ((e j * multiplier N b x w j) *
        avg μ (star x) (fun u => F u x ^ 2) j)) := by
      refine mono (fun j => (pos hb j).le) fun j => ?_
      exact (mul_le_mul_of_nonneg_left (h j) (he.2.2.1 j)).trans_eq (by dsimp [a,μ];ring)
    _ ≤ _ := by
      rw [scalar,Local56.project (pos hb) k]
      simp_rw [mul_left_comm (e _) a,scalar]
      have v := reduced g hb hL hh hL' hl hs hw he hW
      have d : 0 ≤ a := (rate_pos hb _ _).le
      dsimp only [μ]
      linarith only [mul_le_mul_of_nonneg_left v d]

end Raise58
