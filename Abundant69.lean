module
public import Drift69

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
variable {X : Finset V} {t' : LState (cut G X) S} {s' : Space i t'} {ℓ T p r₀ u' : ℝ}

def tr (G : Network V) := univ.filter (RegularB50.triangle G)

lemma healthy {v : V} (h : v ∉ tr G) (X : Finset V) : Tree (cut G X) v := by
  have ht : Indep G (G.nb v) := by
    by_contra j;exact h (mem_filter.mpr ⟨mem_univ _,j⟩)
  exact fun y hy z hz he => ht y ((mem_cut G).mp hy).2.2 z ((mem_cut G).mp hz).2.2
    ((mem_cut G).mp he).2.2

lemma hosts (h : Background54.enough b T ℓ t' i)
    (hn : (X.card:ℝ)+(tr G).card+s'.val.card ≤ Fintype.card V/1024) :
    ∃ Y : Finset V, Disjoint Y X ∧ (Fintype.card V:ℝ)/1024 ≤ Y.card ∧
      ∀ y ∈ Y, Tree (cut G X) y ∧ y ∉ s'.val ∧ y ∈ domain t' i ∧
        1/(T*ℓ) ≤ Star53.act b t' y := by
  let J := univ.filter (Background54.active b T ℓ t' i)
  let K := X ∪ tr G ∪ s'.val
  have hK : (K.card:ℝ) ≤ (Fintype.card V:ℝ)/1024 := by
    have h₁ := card_union_le X (tr G)
    have h₂ := card_union_le (X ∪ tr G) s'.val
    have hu : K.card ≤ X.card+(tr G).card+s'.val.card :=
      h₂.trans (Nat.add_le_add_right h₁ _)
    exact le_trans (by exact_mod_cast hu :
      (K.card:ℝ) ≤ (X.card:ℝ)+(tr G).card+s'.val.card) hn
  refine ⟨J \ K,disjoint_left.mpr (fun y hy hx =>
    (mem_sdiff.mp hy).2 (mem_union_left _ (mem_union_left _ hx))),?_,?_⟩
  · have ht : (J.card:ℝ) ≤ ((J \ K).card:ℝ) + K.card := by
      have hu := (card_le_card (show J ⊆ (J \ K) ∪ K from fun y hy => by
        by_cases he : y ∈ K
        · exact mem_union_right _ he
        exact mem_union_left _ (mem_sdiff.mpr ⟨hy,he⟩))).trans (card_union_le _ _)
      exact_mod_cast hu
    unfold Background54.enough at h
    rw [Rare44.mass_eq_card] at h
    change (Fintype.card V:ℝ)/512 ≤ J.card at h
    linarith only [h,hK,ht]
  intro y hy
  obtain ⟨hj,hk⟩ := mem_sdiff.mp hy
  exact ⟨healthy (fun he => hk (mem_union_left _ (mem_union_right _ he))) _,
    fun he => hk (mem_union_right _ he),(mem_filter.mp hj).2⟩

theorem enough_for_rich [Nonempty V] (hd : 0 < d)
    (h : Background54.enough b T ℓ t' i)
    (hn : (X.card:ℝ)+(tr G).card+s'.val.card ≤ Fintype.card V/1024)
    (hs : ¬ excessLevel d b u s') (he : 0 < u') (ht : 0 < r₀) (hp : 0 ≤ 1/(T*ℓ))
    (hH : H ≤ r₀ *((1/(T*ℓ))/(1+1/(T*ℓ))*exp (-((u+2+u')/(1-L)))))
    (h₁ : 3*r₀ ≤ d/(Fintype.card V:ℝ)*
      ((Fintype.card V:ℝ)/1024-100*L*(u+2)*Fintype.card V/u'^2))
    (h₂ : 100*d*Fintype.card V + r₀*(2*2*Fintype.card V) ≤ (J₀-X.card)*r₀^2) :
    Rich d J₀ H L s' b := by
  obtain ⟨Y,hY,hy,hj⟩ := hosts h hn
  exact ⟨Y,u+2,u',r₀,1/(T*ℓ),hY,ht,he,hp,le_of_not_gt hs,hH,
    h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) (by positivity)),
    le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ Y)) (by positivity)) le_rfl) h₂,hj⟩
#print axioms enough_for_rich

end Mean69
