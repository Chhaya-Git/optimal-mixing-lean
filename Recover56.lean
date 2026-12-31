module
public import Side56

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

def data (F : Space i t → V → ℝ) (b : ℝ) : Fields (Space i t) V where
  A j x := available i t j.val x
  F := F
  e j x y := err F b x (ball G x ∪ ball G y) j
  b j x := avg (mass b i t) (star x) (fun r => F r x) j
  p j x := P b x j
  Q j x y := Q b x y j
  r j x y := avg (mass b i t) (star x) (err F b x (ball G x ∪ ball G y)) j

lemma recover (hb : 0 < b) (hs : Supported F)
    (h : y ∈ G.nb x) (he : ball G x ⊆ D) (g : Safe G (ball G x) D y)
    (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) {j : Space i t}
    (e : ext D j = ext D s) :
    (data F b).b j x = (side F hb hs h he hl hl' s).b j := by
  let μ := mass b i t
  have hsr : reads (star x) (slope F b x D) :=
    fun a c v => measured F b x D a c (sub he i t a c v)
  have eq : avg μ (star x) (err F b x D) j =
      avg μ (star x) (fun k => F k x) j - slope F b x D j * avg μ (star x) (A x) j := by
    unfold err
    rw [← pull hsr]
    exact Star53.sub _ _ _
  change avg μ (star x) (fun k => F k x) j =
    avg μ (ext D) (fun k => F k x) s * ((1-Q b x y j)/(1-avg μ (ext D) (occ y) s)) +
      avg μ (star x) (err F b x D) j
  rw [eq,measured F b x D j s e]
  dsimp only [μ]
  rw [transfer hb h g he (hl _) hl' e,← mul_assoc (slope _ _ _ _ _),scale hb hs]
  ring

end Local56
