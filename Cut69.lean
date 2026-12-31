module
public import Mean69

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
variable {ℓ T p r₀ u' a v : ℝ}

variable {K : ℝ}
def RampCost (n d L v a K J R δ W u u' : ℝ) :=
  0 < W ∧ 0 ≤ R ∧
  d/n*(R*R*L) ≤ δ ∧ d/n*(R*R*R*L) ≤ 1 ∧
  v+d/n*(K*L) ≤ u ∧ d/n*(L*a+(K+J)*L) ≤ u' ∧
  d/n*(W+(J+R*R)*L)+2*u' ≤ u

lemma cost_cut [Nonempty V] (h : Miss G d L v a) (hd : 0 < d)
    (hb : 0 < b) (hl : 0 ≤ L) (hm : L < 1) (ha : ∀ x, Star53.act b t' x ≤ L)
    (hx : (X.card:ℝ) ≤ K) (ht : Rare44.mass (RegularB50.triangle G) ≤ H)
    (hr : ∀ y, ((ball (cut G X) y).card:ℝ) ≤ R)
    (hc : RampCost (Fintype.card V) d L v a K H R δ W u u') :
    Ramp (LocalU50.N (cut G X)) (excessLevel (t:=t') (i:=i) d b u) b R δ W := by
  rw [Rare44.mass_eq_card] at ht
  change ((tr G).card:ℝ) ≤ H at ht
  obtain ⟨hW,hp,hδ,h₁,he,h₂,h₃⟩ := hc
  have hn : 0 ≤ d/(Fintype.card V:ℝ) := by positivity
  apply switch_on (A:=fun w => univ \ omitSet (cut G X) (tr G) w)
    hd hb hl ha hp hr (fun y => filter_subset _ _) hδ h₁ _ _ hW
  · intro w s hs
    have j := one_bound h hd hb hl hm ha
      (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hx hl) hn)) he) hs
      (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (add_le_add hx ht) hl)) hn) h₂)
    exact drift_lower hd hb hl ha ((omit_card hr w).trans (add_le_add ht le_rfl)) j hs h₃
  · exact fun w v hv => healthy (fun he => (mem_sdiff.mp hv).2 (mem_union_left _ he)) X
  exact fun w v hv => far_from (mem_sdiff.mp hv).2
#print axioms cost_cut

omit [Fintype V] in
lemma size (h : ∀ y, ((G.nb y).card:ℝ) ≤ d) (X : Finset V) (x : V) :
    ((ball (cut G X) x).card:ℝ) ≤ d+1 := by
  have a : (cut G X).nb x ⊆ G.nb x := fun _ hy => ((mem_cut G).mp hy).2.2
  rw [ball,card_insert_of_notMem ((cut G X).loopless _),Nat.cast_add,Nat.cast_one]
  exact add_le_add ((Nat.cast_le.mpr (card_le_card a)).trans (h x)) le_rfl

end Mean69
