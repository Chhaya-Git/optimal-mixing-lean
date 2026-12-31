module
public import ConditionY50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset Rare44 BitsT50 MissT50

variable {E : Type*}

/-- There is a unique success among the coordinates in S, and it lies in T. -/
def sole (S T : Finset E) (s : Bits E) : Prop :=
  ∃ e ∈ T, s e = true ∧ miss (S.erase e) s

theorem sole_skip {S T : Finset E} {e : E} (ht : T ⊆ S) (he : e ∉ S) :
    FinnerT50.skip e (fun s => ind (sole S T s)) := by
  intro s t h
  have hs : sole S T s ↔ sole S T t := by
    unfold sole
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [h k (by rintro rfl; exact he (ht hk))]
    refine and_congr Iff.rfl ?_
    unfold miss
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [h j (by rintro rfl; exact he (mem_erase.mp hj).2)]
  simp [hs]

/-- The events specifying different unique successes are disjoint. -/
private lemma sole_sum {S T : Finset E} (ht : T ⊆ S) (t : Bits E) :
    ind (sole S T t) = ∑ e ∈ T, ind (t e = true ∧ miss (S.erase e) t) := by
  by_cases h : sole S T t
  · rw [ind_pos h]
    obtain ⟨e,he,hs,hm⟩ := h
    rw [sum_eq_single_of_mem e he]
    · exact (ind_pos ⟨hs,hm⟩).symm
    · intro k hk hne
      exact ind_neg fun hh => Bool.false_ne_true
        ((hm k (mem_erase.mpr ⟨hne,ht hk⟩)).symm.trans hh.1)
  · rw [ind_neg h]
    exact (sum_eq_zero (fun e he => ind_neg fun hh => h ⟨e, he, hh⟩)).symm

/-- Remove the case of no successes from the event that all other
coordinates fail. No division by a Bernoulli probability is used. -/
private lemma one_success {S : Finset E} {e : E} (he : e ∈ S) (p : ℝ)
    (l : List E) (hd : l.Nodup) (hl : ∀ k ∈ S, k ∈ l) (s : Bits E) :
    mean p l (fun t => ind (t e = true ∧ miss (S.erase e) t)) s =
      p*(1-p)^(S.card-1) := by
  have h (t : Bits E) : ind (t e = true ∧ miss (S.erase e) t) =
      ind (miss (S.erase e) t) + (-1) * ind (miss S t) := by
    cases ht : t e with
    | true =>
      have ha : ¬miss S t := fun h => Bool.false_ne_true ((h e he).symm.trans ht)
      simp [ind_neg ha]
    | false =>
      have ha : miss S t ↔ miss (S.erase e) t := by
        refine ⟨fun h k hk => h k (mem_erase.mp hk).2, ?_⟩
        intro h k hk
        by_cases hke : k = e
        · exact hke.symm ▸ ht
        · exact h k (mem_erase.mpr ⟨hke,hk⟩)
      by_cases hb : miss (S.erase e) t <;> simp [ha, hb, ind]
  have hl' : ∀ k ∈ S.erase e, k ∈ l := fun k hk => hl k (mem_erase.mp hk).2
  simp only [h, BitsT50.add, BitsT50.mul, probability hd hl' p s, probability hd hl p s]
  rw [← card_erase_of_mem he, ← card_erase_add_one he, pow_succ]
  ring

theorem sole_prob (p : ℝ) (S T : Finset E) (ht : T ⊆ S) (l : List E)
    (hd : l.Nodup) (hl : ∀ e ∈ S, e ∈ l) (s : Bits E) :
    mean p l (fun t => ind (sole S T t)) s = T.card*p*(1-p)^(S.card-1) := by
  simp only [sole_sum ht]
  rw [TrialsT50.fin_sum p l (fun e t => ind (t e = true ∧ miss (S.erase e) t)) T s]
  rw [sum_congr rfl (fun e he => one_success (ht he) p l hd hl s),
    sum_const, nsmul_eq_mul, mul_assoc]

end PaperB.Tables92

#print axioms PaperB.Tables92.sole_skip
#print axioms PaperB.Tables92.sole_prob
