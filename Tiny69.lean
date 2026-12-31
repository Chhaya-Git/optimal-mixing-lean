module
public import Abundant69

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Mean69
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
open Smooth68
variable {d u H J₀ : ℝ}

open Free45
variable {X I : Finset V} {t' : LState (cut G X) S} {j : Space i t'}

theorem tiny [Nonempty V] (h : Centred45.residual G d) (hd : 10^12 ≤ d)
    (hi : Indep G I) : (I.card:ℝ) ≤ Fintype.card V / 8192 := by
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hs : 0 < d := by linarith
  let f := fun y => if y ∈ I then (1:ℝ) else 0
  have sum_f : ∑ y, f y = (I.card:ℝ) := by
    rw [← sum_subset (subset_univ I) (fun y _ hy => ite_eq_right hy)]
    exact (sum_congr rfl (fun y hy => ite_eq_left hy : ∀ y ∈ I, f y = 1)).trans (by simp)
  have sq_f : ∑ y, f y ^2 = (I.card:ℝ) := by
    refine Eq.trans (sum_congr rfl ?_) sum_f
    intro y _
    simp only [f]; split <;> simp
  have z := h f
  rw [sq_f,sum_f] at z
  have e := le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun x _ _ => sq_nonneg _)) z
  have k (x : V) (hx : x ∈ I) : ∑ y ∈ G.nb x, f y = 0 :=
    sum_eq_zero fun y hy => ite_eq_right (hi x hx y hy)
  have p : I.card*(d/(Fintype.card V:ℝ)*I.card)^2 ≤ 100*d*I.card := by
    refine le_trans ?_ e
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => by rw [k x hx,zero_sub,neg_sq]
  by_contra! hI
  have hi' : 0 < (I.card:ℝ) := by linarith
  rw [mul_comm (100*d)] at p
  have q := le_of_mul_le_mul_left p hi'
  have g : d / 8192 < d / (Fintype.card V:ℝ) * I.card := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hn]
    linarith only [mul_lt_mul_of_pos_left hI hs]
  have r := pow_le_pow_left₀ (by positivity) g.le 2
  nlinarith only [mul_le_mul_of_nonneg_right hd hs.le,r,q,hs]

theorem available [Nonempty V] (h : Centred45.residual G d) (hd : 10^12 ≤ d)
    (hx : (X.card:ℝ) ≤ Fintype.card V/4096)
    (ht : Rare44.mass (RegularB50.triangle G) ≤ Fintype.card V/4096) :
    (X.card:ℝ)+(tr G).card+j.val.card ≤ Fintype.card V/1024 := by
  have he : Indep G (j.val \ X) := by
    intro x hx' y hy he'
    exact j.property.2 x (mem_sdiff.mp hx').1 y
      ((mem_cut G).mpr ⟨(mem_sdiff.mp hx').2,(mem_sdiff.mp he').2,hy⟩)
      (mem_sdiff.mp he').1
  have k := tiny h hd he
  have e : (j.val.card:ℝ) ≤ ((j.val \ X).card:ℝ)+X.card := by
    have hu := (card_le_card (show j.val ⊆ (j.val \ X) ∪ X from fun y hy => by
      by_cases hz : y ∈ X
      · exact mem_union_right _ hz
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hz⟩))).trans (card_union_le _ _)
    exact_mod_cast hu
  rw [Rare44.mass_eq_card] at ht
  unfold tr
  linarith only [k,e,hx,ht,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

#print axioms available

end Mean69
