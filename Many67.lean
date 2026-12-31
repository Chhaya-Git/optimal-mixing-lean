module
public import Scarce67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56 Free45
variable {C : Type*} {G : Network V} {S : V → Finset C} {X : Finset V}
    {i : C} {t : LState (cut G X) S} {x : V} {b : ℝ} {s : Space i t}
    {d u w a H r p : ℝ}

def Rich (d a H L : ℝ) (s : Space i t) (b : ℝ) :=
  ∃ (Y : Finset V) (u w r p : ℝ), Disjoint Y X ∧
    0 < r ∧ 0 < w ∧ 0 ≤ p ∧
    average d (fun y => single b y s) ≤ u ∧
    H ≤ r*(p/(1+p)*exp (-((u+w)/(1-L)))) ∧
    3*r ≤ d/(Fintype.card V:ℝ)*
      ((Y.card:ℝ) - 100 * L * u * Fintype.card V / w^2) ∧
    100*d*Y.card + r*(2*2*Fintype.card V) ≤ (a-X.card)*r^2 ∧
    ∀ y ∈ Y, Tree (cut G X) y ∧ y ∉ s.val ∧ y ∈ domain t i ∧ p ≤ Star53.act b t y

theorem many [Nonempty V] (h : Centred45.residual G d) (hd : 0 < d) (hl : 0 < L)
    (hm : L < 1) (hb : 0 < b) (ha : ∀ x, Star53.act b t x ≤ L)
    (e : Rich d a H L s b) :
    ∃ Y, Stable65.Large Y X d a H (fun y => Local56.P b y s) := by
  obtain ⟨Y,u,w,r,p,hY,hr,hw,hp,m,hH,h₁,h₂,h₃⟩ := e
  let f := fun y => single b y s
  let B := excess G (u+w) f
  have hj (y : V) : 0 ≤ f y ∧ f y ≤ L :=
    bounded hb (ha y) (mem_singleton_self y) s
  have hk := rare h hd hl.le f (fun y => (hj y).1) (fun y => (hj y).2) m hw
  have sz : (Y.card:ℝ) ≤ ((Y \ B).card:ℝ) + B.card := by
    have hz : Y ⊆ (Y \ B) ∪ B := by
      intro z hz
      by_cases h : z ∈ B
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    exact_mod_cast ((card_le_card hz).trans (card_union_le _ _))
  refine ⟨Y \ B,Disjoint.mono_left sdiff_subset hY,r,
    p/(1+p)*exp (-((u+w)/(1-L))),hr,by positivity,hH,?_,?_,?_⟩
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (sz.trans (add_le_add le_rfl hk))) (by positivity))
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)) le_rfl) h₂
  intro y hy
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
  obtain ⟨hg,hv,hu,ha'⟩ := h₃ y hy
  have pr := (marginal hb hm ha hg hv hu).1
  have g := small_row hb ha hz
  refine le_trans (mul_le_mul ?_ ?_ (exp_pos _).le ?_) pr
  · apply (div_le_div_iff₀ (by positivity) (by linarith only [hp,ha'])).mpr
    nlinarith only [ha']
  · exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right g (by linarith only [hm])))
  exact div_nonneg (hp.trans ha') (by linarith only [hp,ha'])
#print axioms many

end Vacant67
