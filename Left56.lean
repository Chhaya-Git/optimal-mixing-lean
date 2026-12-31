module
public import Recover56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}
variable {F : Space i t → V → ℝ}

lemma joint_left (hb : 0 < b) (hs : Supported F) (h : y ∈ G.nb x) (g : separate G x y)
    (a : Safe G (ball G x) (ball G x ∪ ball G y) y)
    (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) (s : Space i t) :
    let μ := mass b i t
    let E := ext (ball G x ∪ ball G y)
    let m := data F b
    avg μ E (fun j => m.left j x y * m.left j y x) s =
    avg μ E (fun j => F j x) s * avg μ E (fun j => F j y) s /
      (1-avg μ E (occ x) s-avg μ E (occ y) s) := by
  intro μ E m
  let D := ball G x ∪ ball G y
  have hx : x ∈ D := mem_union_left _ (mem_insert_self _ _)
  have hy : y ∈ D := mem_union_right _ (mem_insert_self _ _)
  have den : 0 < 1-avg μ E (occ x) s-avg μ E (occ y) s := by
    dsimp only [μ,E]
    linarith [(bounded hb (hl x) hx s).2,(bounded hb (hl y) hy s).2]
  have e : (fun j => m.left j x y * m.left j y x) =
      fun j => (slope F b x D j * slope F b y D j) * (A x j * A y j) := by
    funext j
    dsimp only [m,data,Fields.left,err,D]
    rw [union_comm (ball G y)];ring
  have r : reads E (fun j => slope F b x D j * slope F b y D j) :=
    fun i k z => congrArg₂ (· * ·) (measured _ _ _ _ i k z) (measured _ _ _ _ i k z)
  rw [e,pull r,eq_div_iff den.ne',mul_assoc]
  dsimp only [μ,E]
  rw [joint_prob hb h g a hx,← scale hb hs x D s,← scale hb hs y D s]
  ring

end Local56
