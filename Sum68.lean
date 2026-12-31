module
public import Incidence68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}

def drift (b : ℝ) (D : Finset V) (s : Space i t) :=
  ∑ x ∈ D, (single b x s - 2 * Local56.P b x s)

theorem total (hb : 0 < b) (hl : 0 ≤ L) (hL : L ≤ 1/2)
    (ha : ∀ x, Star53.act b t x ≤ L) (hr : ∀ y, ((ball G y).card:ℝ) ≤ R)
    (ht : ∀ v ∈ D, Tree G v) (hd : ∀ v ∈ D, Disjoint (ball G v) (ball G w))
    (hf : Supported F) {φ : Space i t → ℝ} (hφ : ∀ i, |φ i| ≤ 1)
    (ho : ∀ x ∈ D, ∀ j k : Space i t, star x k = star x j → |φ k-φ j| ≤ δ) :
    mean (mass b i t) (fun j => drift b D j * (φ j * F j w)^2) ≤
    (8*L*R)*mean (mass b i t) (fun j => work F b (far G (Flat V)) j w) +
    (4*L*δ^2*Fintype.card V)*mean (mass b i t) (fun j => F j w^2) := by
  let μ := mass b i t
  let g := fun j => F j w
  let Q := mean μ (fun j => g j^2)
  have h (x : V) (hx : x ∈ D) :
      mean μ (fun j => (single b x j - 2*Local56.P b x j)*(φ j*F j w)^2) ≤
       8*L*mean μ (sum_cost g b (ball G x)) + 4*L*δ^2*Q := by
    have k := one hb hl hL (ha x) (ht x hx) g hφ (ho x hx)
    simp_rw [sub_mul,mul_assoc (2:ℝ),Star53.sub,scalar]
    unfold test at k
    unfold Q
    unfold μ g at *
    linarith only [k]
  have v := sum_le_sum h
  rw [Local56.many,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at v
  simp_rw [drift,sum_mul]
  refine v.trans (add_le_add ?_ ?_)
  · rw [mul_assoc (8*L)]
    exact mul_le_mul_of_nonneg_left (integrated hb hf hr hd) (by positivity)
  have hp : 0 ≤ Q := sum_nonneg fun j _ => mul_nonneg (pos hb j).le (sq_nonneg _)
  change (D.card:ℝ)*(4*L*δ^2*Q) ≤ 4*L*δ^2*Fintype.card V*Q
  rw [mul_assoc (4*L*δ^2),mul_left_comm (D.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    hp) (by positivity)
#print axioms total

end Smooth68
