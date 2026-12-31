module
public import CompareZ50

@[expose] public section

/-! Count weighted switches by a recoverable map between
two sets of graphs with tickets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ActionsZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open MovesY50
omit [Fintype V]

def actions {I : Type*} [Fintype I] (X : Family V) (F : Links V → Finset I) :=
  (X ×ˢ univ).filter fun e => e.2 ∈ F e.1

variable {I : Type*} [Fintype I] {X Y : Family V}
  {F J : Links V → Finset I} {w : Links V → ℝ} {e : Links V × I}

lemma mem : e ∈ actions X F ↔ e.1 ∈ X ∧ e.2 ∈ F e.1 := by simp [actions]

lemma sum (X : Family V) (F : Links V → Finset I) (w : Links V → ℝ) :
    (∑ e ∈ actions X F, w e.1) = ∑ D ∈ X, (F D).card * w D := by
  rw [actions,sum_filter,sum_product]
  refine sum_congr rfl fun D _ => ?_
  simp only [← sum_filter,sum_const,nsmul_eq_mul]
  simp

theorem compare (hw : ∀ D, 0 ≤ w D) (K L : ℕ)
    (hF : ∀ D ∈ X, K ≤ (F D).card) (hJ : ∀ D ∈ Y, (J D).card ≤ L)
    (f g : Links V → I → Links V)
    (h : ∀ D ∈ X, ∀ i ∈ F D,
      f D i ∈ Y ∧ i ∈ J (f D i) ∧ g (f D i) i = D ∧ w D ≤ w (f D i)) :
    (K:ℝ) * (∑ D ∈ X, w D) ≤ (L:ℝ) * ∑ D ∈ Y, w D := by
  let φ (e : Links V × I) := (f e.1 e.2,e.2)
  let ψ (e : Links V × I) := (g e.1 e.2,e.2)
  have hi (e) (he : e ∈ actions X F) :
      φ e ∈ actions Y J ∧ ψ (φ e) = e ∧ w e.1 ≤ w (φ e).1 := by
    have hu := mem.mp he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h e.1 hu.1 e.2 hu.2
    exact ⟨mem.mpr ⟨h₁,h₂⟩,Prod.ext h₃ rfl,h₄⟩
  have inj : Set.InjOn φ ↑(actions X F) := fun a ha b hb he =>
    (hi _ ha).2.1.symm.trans ((congrArg ψ he).trans (hi _ hb).2.1)
  have sub : (actions X F).image φ ⊆ actions Y J := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (hi a ha).1
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ e ∈ actions X F, w e.1 := by
      rw [ActionsZ50.sum]
      exact sum_le_sum fun D hD =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hF D hD)) (hw _)
    _ ≤ ∑ e ∈ actions X F, w (φ e).1 := sum_le_sum fun e he => (hi e he).2.2
    _ = ∑ e ∈ (actions X F).image φ, w e.1 := (sum_image (f:=fun e => w e.1) inj).symm
    _ ≤ ∑ e ∈ actions Y J, w e.1 := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hw _)
    _ ≤ _ := by
      rw [ActionsZ50.sum]
      exact sum_le_sum fun D hD =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hJ D hD)) (hw _)

end ActionsZ50
#print axioms ActionsZ50.compare
