module
public import Scale56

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

def P (b : ℝ) (x : V) (s : Space i t) := avg (mass b i t) (star x) (occ x) s
def Q (b : ℝ) (x y : V) (s : Space i t) := avg (mass b i t) (star x) (occ y) s

lemma transfer (hb : 0 < b) (h : y ∈ G.nb x) (g : Safe G (ball G x) D y)
    (he : ball G x ⊆ D) (hl : Star53.act b t y ≤ L) (hl' : L ≤ 1/4)
    {j : Space i t} (e : ext D j = ext D s) :
    let μ := mass b i t
    avg μ (star x) (A x) j =
    avg μ (ext D) (A x) s * ((1 - Q b x y j)/(1-avg μ (ext D) (occ y) s)) := by
  intro μ
  have v := relation hb h g he j
  dsimp only [μ,Q] at v ⊢
  have hv := (bounded hb hl (he (mem_insert_of_mem h)) s).2
  have ht : 0 < 1-avg (mass b i t) (ext D) (occ y) s := by linarith
  rw [known _ _ (occ y) j s e,known _ _ (A x) j s e] at v
  rw [← mul_div_assoc,eq_div_iff ht.ne']
  exact v

lemma transfer_P (hb : 0 < b) (h : y ∈ G.nb x) (g : Safe G (ball G x) D y)
    (he : ball G x ⊆ D) (hl : Star53.act b t y ≤ L) (hl' : L ≤ 1/4)
    {j : Space i t} (e : ext D j = ext D s) :
    let μ := mass b i t
    P b x j =
      avg μ (ext D) (occ x) s * ((1 - Q b x y j)/(1-avg μ (ext D) (occ y) s)) := by
  intro μ
  have hx : x ∈ ball G x := mem_insert_self _ _
  unfold P star
  dsimp only [μ]
  rw [birth hb hx,birth hb (he hx),mul_assoc]
  exact congrArg (_ * ·) (transfer hb h g he hl hl' e)
end Local56
