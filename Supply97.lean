module
public import Assemble97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}
variable [DecidableEq C] {S D R : Finset V} {b : C} {k B : ℕ} {p : ℝ}

def freq (G : Network V) (s : V → C) (x : V) (i : C) :=
  ((G.nb x).filter fun y => s y = i).card

theorem freq_sum (G : Network V) (s : V → C) (x : V) (M : Finset C) :
    ∑ i ∈ M, freq G s x i = (blockers G s x M).card := by
  have hm : ∀ y ∈ blockers G s x M, s y ∈ M := fun _ hy => (mem_filter.mp hy).2
  have hh := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i hi
  unfold freq
  congr 1
  ext y
  simp only [blockers,mem_filter]
  exact ⟨fun ⟨hy,he⟩ => ⟨⟨hy,he.symm ▸ hi⟩,he⟩,fun h => ⟨h.1.1,h.2⟩⟩

/-- A list with k plus h available colours, when the degree is at
most h times a cap, contains k choices with at most cap blockers each. -/
theorem cheap (G : Network V) (s : V → C) (x : V) (M : Finset C)
    {h cap : ℕ} (hd : (G.nb x).card ≤ h*cap)
    (hm : k+h ≤ M.card) :
    ∃ L ⊆ M, k ≤ L.card ∧ (blockers G s x L).card ≤ k*cap := by
  let E := M.filter fun i => cap < freq G s x i
  have he : E.card ≤ h := by
    have hc : E.card * (cap+1) ≤ h*cap := calc
      _ = ∑ _ ∈ E, (cap+1) := by simp
      _ ≤ ∑ i ∈ E, freq G s x i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ = _ := freq_sum G s x E
      _ ≤ _ := (card_le_card (filter_subset _ _)).trans hd
    exact Nat.le_of_mul_le_mul_right
      (hc.trans (Nat.mul_le_mul_left h (Nat.le_succ cap))) (by omega)
  obtain ⟨L,hL,hk⟩ := exists_subset_card_eq
    (show k ≤ (M \ E).card from by
      rw [card_sdiff_of_subset (filter_subset _ _)]
      change k ≤ M.card - E.card
      omega)
  refine ⟨L,hL.trans sdiff_subset,hk.ge,?_⟩
  rw [← freq_sum]
  calc
    _ ≤ ∑ _ ∈ L, cap := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hin,hout⟩ := mem_sdiff.mp (hL hi)
      exact le_of_not_gt fun hgt => hout (mem_filter.mpr ⟨hin,hgt⟩)
    _ = _ := by simp [hk]

end PaperB.Clear97
#print axioms PaperB.Clear97.freq_sum
#print axioms PaperB.Clear97.cheap
