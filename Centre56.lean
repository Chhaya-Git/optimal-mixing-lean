module
public import Joint56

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

def Supported (F : Space i t → V → ℝ) :=
  ∀ s x, ¬ available i t s.val x → F s x = 0
def slope (F : Space i t → V → ℝ) (b : ℝ) (x : V) (D : Finset V) (j : Space i t) :=
  avg (mass b i t) (ext D) (fun k => F k x) j /
    avg (mass b i t) (ext D) (A x) j
def err (F : Space i t → V → ℝ) (b : ℝ) (x : V) (D : Finset V) (j : Space i t) :=
  F j x - slope F b x D j * A x j

lemma measured (F : Space i t → V → ℝ) (b : ℝ) (x : V) (D : Finset V) :
    reads (ext D) (slope F b x D) := by
  intro j k e
  unfold slope
  rw [known _ _ _ _ _ e,known _ _ (A x) _ _ e]

lemma amount (hb : 0 < b) (x : V) (D : Finset V) (s : Space i t) :
    0 ≤ avg (mass b i t) (ext D) (A x) s ∧ avg (mass b i t) (ext D) (A x) s ≤ 1 := by
  have e : ∀ j : Space i t, 0 ≤ A x j ∧ A x j ≤ 1 := by
    intro j; unfold A; split <;> norm_num
  exact ⟨sum_nonneg fun j _ => mul_nonneg (nn (pos hb) _ _ _) (e j).1,
    (mono (nn (pos hb) _ _) (fun j => (e j).2)).trans_eq (constant (stoch (pos hb) _ _) _)⟩

lemma bounded (hb : 0 < b) (hl : Star53.act b t x ≤ L) (hx : x ∈ D) (s : Space i t) :
    0 ≤ avg (mass b i t) (ext D) (occ x) s ∧ avg (mass b i t) (ext D) (occ x) s ≤ L := by
  rw [birth hb hx]
  have h : 0 ≤ Star53.act b t x := (rate_pos hb x t).le
  exact ⟨mul_nonneg h (amount hb _ _ _).1,(mul_le_of_le_one_right h (amount hb _ _ _).2).trans hl⟩

end Local56
