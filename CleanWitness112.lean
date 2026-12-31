module
public import CleanDirty112

@[expose] public section

/-! Split losses across rows and columns. Each loss requires at least
one occurrence of a single specified cell. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem clean_union112 {ι : Type*} (ht : Law t) (W : Finset ι)
    (E : (Fin d → Cell q) → Prop) (P : ι → (Fin d → Cell q) → Prop)
    (he : ∀ z, E z → ∃ k ∈ W, P k z) :
    chance E t ≤ ∑ k ∈ W, chance (P k) t := by
  unfold chance
  rw [sum_comm (s:=W)]
  refine sum_le_sum fun z _ => ?_
  have hn (k) (_ : k ∈ W) : 0 ≤ wordWeight (P k) t z :=
    ite_nonneg (prod_nonneg fun _ _ => ht.nn _) le_rfl
  by_cases h : E z
  · obtain ⟨k,hk,hz⟩ := he z h
    refine le_trans (le_of_eq ?_) (single_le_sum hn hk)
    simp [wordWeight,h,hz]
  rw [wordWeight,ite_eq_right h]
  exact sum_nonneg hn

theorem clean_split112 (ht : Law t) (d : ℕ) (I J : Finset (Fin q)) (b : Cell q) :
    chance (d:=d) (dirty112 I J {b.1} {b.2}) t ≤
      (∑ i ∈ I.erase b.1, chance (d:=d) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).1 = i ∧ (z k).2 ≠ b.2)) ∧ (∃ k, z k = (i,b.2))) t) +
      (∑ j ∈ J.erase b.2, chance (d:=d) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).2 = j ∧ (z k).1 ≠ b.1)) ∧ (∃ k, z k = (b.1,j))) t) := by
  let R := fun (i : Fin q) (z : Fin d → Cell q) => cover111 I J z ∧
    (∀ k, ¬((z k).1 = i ∧ (z k).2 ≠ b.2)) ∧ (∃ k, z k = (i,b.2))
  let C := fun (j : Fin q) (z : Fin d → Cell q) => cover111 I J z ∧
    (∀ k, ¬((z k).2 = j ∧ (z k).1 ≠ b.1)) ∧ (∃ k, z k = (b.1,j))
  let P : Fin q ⊕ Fin q → (Fin d → Cell q) → Prop := Sum.elim R C
  have hs : ∀ z, dirty112 I J {b.1} {b.2} z →
      ∃ k ∈ (I.erase b.1).disjSum (J.erase b.2), P k z := by
    rintro z ⟨hz,hc⟩
    simp only [sdiff_singleton_eq_erase,clean112,mem_singleton] at hc
    rcases not_and_or.mp hc with h | h
    · obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨hi,hn⟩ := not_imp.mp hi
      obtain ⟨hne,hI⟩ := mem_erase.mp hi
      have hp (k : Fin d) : ¬((z k).1 = i ∧ (z k).2 ≠ b.2) := by
        rintro ⟨he,hh⟩
        exact hn ⟨k,he,he ▸ hne,hh⟩
      obtain ⟨k,hk⟩ := hz.1 i hI
      refine ⟨Sum.inl i,by simpa using hi,hz,hp,k,Prod.ext hk ?_⟩
      exact not_not.mp fun h => hp k ⟨hk,h⟩
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hn⟩ := not_imp.mp hj
    obtain ⟨hne,hJ⟩ := mem_erase.mp hj
    have hp (k : Fin d) : ¬((z k).2 = j ∧ (z k).1 ≠ b.1) := by
      rintro ⟨he,hh⟩
      exact hn ⟨k,he,hh,he ▸ hne⟩
    obtain ⟨k,hk⟩ := hz.2 j hJ
    refine ⟨Sum.inr j,by simpa using hj,hz,hp,k,Prod.ext ?_ hk⟩
    exact not_not.mp fun h => hp k ⟨hk,h⟩
  have hu := clean_union112 ht _ _ P hs
  rw [sum_disjSum] at hu
  exact hu

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_union112
#print axioms PaperB.Overlap107.clean_split112
