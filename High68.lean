module
public import Sum68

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
open Raise58
variable {N : Network V} {B : Space i t → Prop} {φ : Space i t → ℝ} {A : V → Finset V}

def Ramp (N : Network V) (B : Space i t → Prop) (b R δ W : ℝ) :=
  ∃ (A : V → Finset V) (φ : Space i t → ℝ),
    (∀ y, ((ball G y).card:ℝ) ≤ R) ∧
    (∀ w v, v ∈ A w → Tree G v) ∧
    (∀ w v, v ∈ A w → Disjoint (ball G v) (ball G w)) ∧
    (∀ j, |φ j| ≤ 1) ∧
    (∀ w v, v ∈ A w → ∀ j k : Space i t, star v k = star v j → |φ k-φ j| ≤ δ) ∧
    (∀ w j, W * mask N B w j ≤ drift b (A w) j * (φ j)^2)

theorem site (hb : 0 < b) (hl : 0 ≤ L) (hL : L ≤ 1/2)
    (ha : ∀ x, Star53.act b t x ≤ L) (hf : Supported F)
    (h : Ramp N B b R δ W) (w : V) :
    W*mean (mass b i t) (fun j => mask N B w j * (Star53.act b t w * F j w^2)) ≤
    8*L*R*mean (mass b i t) (fun j => Star53.act b t w * work F b (far G (Flat V)) j w) +
    4*L*δ^2*Fintype.card V*mean (mass b i t) (fun j => Star53.act b t w * F j w^2) := by
  obtain ⟨A,φ,hr,ht,hd,hφ,ho,hp⟩ := h
  have hu := total hb hl hL ha hr (ht w) (hd w) hf hφ (ho w)
  have hnp : 0 ≤ Star53.act b t w := (rate_pos hb _ _).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hnp).trans_eq ?_)
  · rw [← scalar,← scalar]
    refine mono (fun j => (pos hb j).le) ?_
    intro j
    linarith only [mul_le_mul_of_nonneg_right (hp w j) (mul_nonneg hnp (sq_nonneg (F j w)))]
  rw [scalar,scalar];ring

variable [Fintype C]
theorem averaged (hb : 0 < b) (hl : 0 ≤ L) (hL : L ≤ 1/2)
    (ha : ∀ x, Star53.act b t x ≤ L)
    (f : LState G S → ℝ) (u : ℝ)
    (h : Ramp N B b R δ W) :
    let μ := mass b i t
    let F := value f u b i t
    W*mean μ (marks b F (mask N B)) ≤
      8*L*R*mean μ (Diff f u b i t (Flat V)) +
      4*L*δ^2*Fintype.card V*mean μ (fun j => energy (Star53.act b t) (F j)) := by
  have e := sum_le_sum (s:=univ) (fun w _ => site hb hl hL ha (actual f u b i t) h w)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,Local56.many,Local56.many,Local56.many] at e
  simp_rw [to_diff] at e
  exact e
#print axioms averaged

end Smooth68
