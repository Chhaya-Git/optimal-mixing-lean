module
public import Rows56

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

variable {N : Network V}

lemma rows (hb : 0 < b) (hs : Supported F) (g : Clean G N) :
    let a := Star53.act b t
    let μ := mass b i t
    mean μ ((data F b).info a N) ≤ mean μ ((data F b).E a) := by
  intro a μ
  unfold Fields.info Fields.E energy
  rw [← many,← many]
  refine sum_le_sum fun x _ => ?_
  have v := mono (fun j => (pos hb (i:=i) (t:=t) j).le) (info hb hs g x)
  rw [preserve (pos hb)] at v
  simp only [mul_assoc,scalar]
  exact mul_le_mul_of_nonneg_left v (rate_pos hb _ _).le

lemma projection (N : Network V) (hb : 0 < b) (F : Space i t → V → ℝ) :
    let a := Star53.act b t
    let μ := mass b i t
    mean μ ((data F b).rem a N) ≤ mean μ ((data F b).I a N) := by
  intro a μ
  unfold Fields.rem Fields.I incident
  rw [Star53.exchange,Star53.exchange]
  refine cmp fun x y _ => ?_
  rw [scalar]
  have v := shrink (pos hb) (star x) (err F b x (ball G x ∪ ball G y))
  refine (mul_le_mul_of_nonneg_left v (rate_pos hb _ _).le).trans ?_
  rw [← scalar]
  refine mono (fun j => (pos hb j).le) fun j =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have z : 0 ≤ k N a ((data F b).A j) y := by
    unfold k load
    refine sum_nonneg fun u _ => ?_
    split
    · exact (rate_pos hb u t).le
    exact le_rfl
  exact le_mul_of_one_le_right (rate_pos hb x t).le (le_add_of_nonneg_right z)

end Local56
