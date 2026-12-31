module
public import Other56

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

lemma conditional (hb : 0 < b) (g : separate G x y) (h : y ∈ G.nb x)
    (hx : x ∈ D) (s : Space i t) :
    let μ := mass b i t
    avg μ (ext D) (fun j => other x y j * vac y j) s =
      avg μ (ext D) (A y) s + act b t x * avg μ (ext D) (fun j => A x j * A y j) s := by
  intro μ
  have k := insert_avg (other x y) hb hx s
  have v : (fun j : Space i t => A x j * other x y (toggle x j)) =
      (fun j => A x j * A y j) := by
    funext j
    rw [outside g (toggle x j) j (away (mem_insert_self x (G.nb x)) j),mul_comm,other_both h]
  rw [v] at k
  have w : (fun j : Space i t => other x y j * vac y j) =
      (fun j => A y j + occ x j * other x y j) := by
    funext j; linarith only [other_eq h j]
  rw [w,← k,avg,Star53.add]
  rfl

theorem joint_prob (hb : 0 < b) (h : y ∈ G.nb x) (g : separate G x y)
    (a : Safe G (ball G x) D y) (hx : x ∈ D) (s : Space i t) :
    let μ := mass b i t
    avg μ (ext D) (fun j => A x j * A y j) s *
      (1 - avg μ (ext D) (occ x) s - avg μ (ext D) (occ y) s) =
    avg μ (ext D) (A x) s * avg μ (ext D) (A y) s := by
  intro μ
  have z := factor hb h a (other x y) (outside g) s
  have v : (fun j : Space i t => other x y j * A x j) =
      (fun j => A x j * A y j) := funext (other_both h)
  dsimp only [μ] at z ⊢
  rw [v, conditional hb g h hx] at z
  rw [birth hb hx]
  linarith only [z]
#print axioms joint_prob
end Local56
