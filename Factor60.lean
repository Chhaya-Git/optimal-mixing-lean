module
public import Sites60

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Weight60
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

variable {D' : V → Finset V}

open Raise58
lemma factor (hb : 0 < b) (hy : y ∈ G.nb x) (g : separate G x y)
    (hx : x ∈ D) (hv : y ∉ D) (s : Space i t) :
    (1+Star53.act b t y * other x y s) *
      avg (mass b i t) (star x) (clear (insert y D)) s =
      avg (mass b i t) (star x) (clear D) s := by
  have a : y ∈ ball G x := mem_insert_of_mem hy
  have e := insert_avg (clear D) hb a s
  simp_rw [Raise58.both hx hv] at e
  have f : reads (ext (ball G x)) (other (i:=i) (t:=t) x y) := (outside g)
  rw [pull f] at e
  change (1+_)* avg _ (ext (ball G x)) _ _ = avg _ (ext (ball G x)) _ _
  rw [add_mul,one_mul,mul_assoc,←e,avg,avg,←Star53.add]
  simp_rw [split_clear]
  rfl


lemma branch (g : regular G N) (hb : 0 < b) (hy : y ∈ N.nb x)
    (h : D ⊆ sites x (area G x y) s) :
    Cube.Z (Star53.act b t) D * avg (mass b i t) (star y) (clear (insert y D)) s ≤ 1 := by
  induction D using Finset.induction_on with
  | empty =>
    have z : Cube.Z (Star53.act b t) ∅ = 1 := by simp [Cube.Z,Cube.avg,Cube.mass]
    rw [z,one_mul]
    exact (mono (nn (pos hb) _ _) (fun j => (clear_range _ j).2)).trans_eq
      (constant (stoch (pos hb) _ _) _)
  | @insert v D hv ih =>
    obtain ⟨a,d⟩ := insert_subset_iff.mp h
    have e := (mem_filter.mp a).1
    have m := (location g hy e).1
    have n : v ≠ y := fun eq => G.loopless y (eq ▸ m)
    have k := factor hb m (visible g hy e) (mem_insert_self y D) (by simp [n,hv]) s
    rw [open_site g hy a,mul_one] at k
    rw [Cube.size _ hv,insert_comm y v,mul_comm (1+_),mul_assoc,k]
    exact ih d

end Weight60
