module
public import Transfer56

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

lemma sub (he : ball G x ⊆ D) (i : C) (t : LState G S) :
    finer (star x : Space i t → _) (ext D) :=
  fun _ _ e => out.mpr fun z hz => out.mp e z (fun u => hz (he u))

lemma disjoint (hb : 0 < b) (h : y ∈ G.nb x) (hx : x ∈ D) (s : Space i t) :
    avg (mass b i t) (ext D) (occ x) s ≤
    Star53.act b t x * (1-avg (mass b i t) (ext D) (occ y) s) := by
  rw [birth hb hx]
  apply mul_le_mul_of_nonneg_left _ (rate_pos hb _ _).le
  have v := mono (nn (pos hb) (ext D) s) (fun j =>
    show A x j ≤ (1:ℝ) - occ y j by
      by_cases a : available i t j.val x
      · simp [A,a,occ,a.2.2 y h]
      simp [A,a,occ];split <;> norm_num)
  rw [Star53.sub,constant (stoch (pos hb) _ _)] at v
  exact v

def side (F : Space i t → V → ℝ) (hb : 0 < b) (hs : Supported F)
    (h : y ∈ G.nb x) (he : ball G x ⊆ D)
    (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) (s : Space i t) :
    let μ := mass b i t
    Side (K μ (ext D) s) L (avg μ (ext D) (occ x) s) (avg μ (ext D) (occ y) s) := by
  intro μ
  have hx : x ∈ D := he (mem_insert_self _ _)
  have hy : y ∈ ball G x := mem_insert_of_mem h
  have u := bounded hb (hl x) hx s
  have v := bounded hb (hl y) (he hy) s
  refine ⟨avg μ (ext D) (fun j => F j x) s, Q b x y, avg μ (star x) (err F b x D),
    u.1,u.2,v.1,v.2,fun j => (bounded hb (hl y) hy j).1,
    fun j => (bounded hb (hl y) hy j).2,tower (pos hb) (sub he i t) _ s,
    (tower (pos hb) (sub he i t) _ s).trans (zero hb hs x D s),?_⟩
  intro j
  have hz := (bounded hb (hl y) hy j).1
  have ha : 0 < 1-avg μ (ext D) (occ y) s := by dsimp [μ];linarith [v.2]
  rw [← mul_div_assoc,div_le_iff₀ ha]
  refine le_trans (mul_le_of_le_one_right u.1 (by unfold Q star;linarith)) ?_
  exact (disjoint hb h hx s).trans (mul_le_mul_of_nonneg_right (hl _) ha.le)

end Local56
