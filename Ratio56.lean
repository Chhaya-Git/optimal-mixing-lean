module
public import Factors56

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

lemma relation (hb : 0 < b) (h : y ∈ G.nb x) (g : Safe G (ball G x) D y)
    (he : ball G x ⊆ D) (s : Space i t) :
    let μ := mass b i t
    avg μ (star x) (A x) s * (1 - avg μ (ext D) (occ y) s) =
    avg μ (ext D) (A x) s * (1 - avg μ (star x) (occ y) s) := by
  intro μ
  let f := fun j : Space i t =>
    @ite ℝ (star x j = star x s) (Classical.propDecidable _) 1 0
  have hf : reads (star x) f := by intro j k hk; simp [f,hk]
  have r : finer (star x : Space i t → _) (ext D) := fun _ _ e => out.mpr fun z hz =>
    out.mp e z (fun a => hz (he a))
  let l := denom μ (star x) s
  let d := denom μ (ext D) s
  have a : avg μ (ext D) (fun j => f j * A x j) s * d = avg μ (star x) (A x) s * l :=
    slice (pos hb) r s _
  have v : avg μ (ext D) (fun j => f j * vac y j) s * d =
      (1-avg μ (star x) (occ y) s) * l := by
    have e : avg μ (star x) (vac y) s = 1-avg μ (star x) (occ y) s := by
      unfold avg vac
      rw [Star53.sub,constant (stoch (pos hb) _ _)]
    rw [← e]
    exact slice (pos hb) r s _
  have z := factor hb h g f hf s
  apply mul_right_cancel₀ (strict (pos hb) (star x) s).ne'
  calc
    _ = (avg μ (star x) (A x) s * l) * (1-avg μ (ext D) (occ y) s) := mul_right_comm _ _ _
    _ = _ := by
      rw [← a]
      change _ = _ * l
      rw [mul_assoc _ (1-_) l,← v]
      linarith only [congrArg (· * d) z]
end Local56
