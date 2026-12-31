module
public import High68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)

open Vacant67
variable {a k g T A₀ : ℝ}

lemma enn (hb : 0 < b) :
    0 ≤ mean (mass b i t) (fun j => Star53.energy (Star53.act b t) (value f u b i t j)) :=
  sum_nonneg fun _ _ => mul_nonneg (pos hb _).le
    (sum_nonneg fun _ _ => mul_nonneg (rate_pos hb _ _).le (sq_nonneg _))

lemma dnn (hb : 0 < b) {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) :
    0 ≤ mean (mass b i t) (Diff f u b i t w) :=
  sum_nonneg fun _ _ => mul_nonneg (pos hb _).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _)
      (mul_nonneg (mul_nonneg (rate_pos hb _ _).le (rate_pos hb _ _).le) (sq_nonneg _)))

lemma full (hb : 0 < b) (N : Network V) (B : Space i t → Prop) :
    mean (mass b i t) (marks b (value f u b i t) (mask N B)) ≤
    mean (mass b i t) (fun j => Star53.energy (Star53.act b t) (value f u b i t j)) := by
  refine Star53.mono (fun j => (pos hb j).le) fun j => sum_le_sum fun x _ => ?_
  exact mul_le_of_le_one_left (mul_nonneg (rate_pos hb _ _).le (sq_nonneg _))
    ((Vacant67.sees N B x).2.2.2 j)

lemma charged (hb : 0 < b) (T ℓ : ℝ) :
    Background54.charge f u b T ℓ i t =
      (if Background54.enough b T ℓ t i then 0
        else mean (mass b i t) (fun j => Star53.energy (Star53.act b t) (value f u b i t j))) := by
  rw [Background54.charge,field_E f u b i t hb]
  by_cases h : Background54.enough b T ℓ t i <;> simp [Rare44.ind,h]
#print axioms charged

end Smooth68
