module
public import Subset111

@[expose] public section

/-! Charge an occurrence of b to a distinguished position. By
exchangeability, each position costs the probability of b times the
chance of satisfying the remaining conditions with b fixed first. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1400000
variable {q d : ℕ} {t : Cell q → ℝ}

theorem witness_exchangeable112 (ht : Law t) (E : (Fin (d+1) → Cell q) → Prop)
    (he : ∀ z (σ : Equiv.Perm (Fin (d+1))), E (z ∘ σ) ↔ E z) (b : Cell q) :
    chance (fun z => E z ∧ ∃ k, z k = b) t ≤
      ((d:ℝ)+1)*t b * chance (d:=d) (fun z => E (Fin.cons b z)) t := by
  let P := fun (i : Fin (d+1)) (z : Fin (d+1) → Cell q) => E z ∧ z i = b
  have hx (i : Fin (d+1)) : chance (P i) t = chance (P 0) t := by
    let σ := Equiv.swap (0 : Fin (d+1)) i
    let e : Equiv.Perm (Fin (d+1) → Cell q) :=
      ⟨fun z => z ∘ σ, fun z => z ∘ σ.symm,
        fun z => by ext k <;> simp, fun z => by ext k <;> simp⟩
    refine Fintype.sum_equiv e _ _ fun z => ?_
    have hP : P 0 (e z) ↔ P i z := by
      change E (z ∘ σ) ∧ z (σ 0) = b ↔ _
      rw [he,show σ 0 = i from Equiv.swap_apply_left _ _]
    by_cases hz : P i z
    · rw [wordWeight,wordWeight,ite_eq_left hz,ite_eq_left (hP.mpr hz)]
      exact (Fintype.prod_equiv σ (fun k => t (e z k)) (fun k => t (z k)) fun _ => rfl).symm
    rw [wordWeight,wordWeight,ite_eq_right hz,ite_eq_right (mt hP.mp hz)]
  have hhead : chance (P 0) t = t b * chance (d:=d) (fun z => E (Fin.cons b z)) t := by
    rw [chance_cons,sum_eq_single b]
    · simp [P]
    · intro c _ hcb
      simp [chance,wordWeight,P,hcb]
    simp
  calc
    _ ≤ ∑ i, chance (P i) t := by
      unfold chance
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      have hn (i : Fin (d+1)) (_ : i ∈ univ) : 0 ≤ wordWeight (P i) t z :=
        by
          unfold wordWeight
          split
          · exact prod_nonneg fun _ _ => ht.nn _
          exact le_rfl
      by_cases h : E z ∧ ∃ k, z k = b
      · obtain ⟨k,hk⟩ := h.2
        refine le_trans (le_of_eq ?_) (single_le_sum hn (mem_univ k))
        rw [wordWeight,wordWeight,ite_eq_left h,ite_eq_left (show P k z from ⟨h.1,hk⟩)]
      rw [wordWeight,ite_eq_right h]
      exact sum_nonneg hn
    _ = _ := by
      rw [sum_congr rfl (fun i _ => hx i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_succ,hhead,mul_assoc]

theorem witness112 (ht : Law t) (I J : Finset (Fin q)) (F : Cell q → Prop) (b : Cell q) :
    chance (d:=d+1) (fun z => cover111 I J z ∧ (∀ k, ¬ F (z k)) ∧ (∃ k, z k = b)) t ≤
      ((d:ℝ)+1)*t b*chance (d:=d)
        (fun z => cover111 (I.erase b.1) (J.erase b.2) z ∧ (∀ k, ¬ F (z k))) t := by
  let E := fun z : Fin (d+1) → Cell q => cover111 I J z ∧ ∀ k, ¬F (z k)
  have he (z) (σ : Equiv.Perm (Fin (d+1))) : E (z ∘ σ) ↔ E z := by
    refine and_congr (cover_positions111 I J z σ) ⟨?_,fun h i => h (σ i)⟩
    intro h i
    obtain ⟨k,rfl⟩ := σ.surjective i
    exact h k
  refine (chance_mono ht (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)).trans
    ((witness_exchangeable112 ht E he b).trans ?_)
  refine mul_le_mul_of_nonneg_left (chance_mono ht ?_) (mul_nonneg (by positivity) (ht.nn b))
  rintro z ⟨⟨hr,hc⟩,hf⟩
  simp only [needs111,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ] at hr hc
  exact ⟨⟨fun i hi => (hr i (mem_erase.mp hi).2).resolve_left (Ne.symm (mem_erase.mp hi).1),
    fun j hj => (hc j (mem_erase.mp hj).2).resolve_left (Ne.symm (mem_erase.mp hj).1)⟩,
    fun k => by simpa using hf k.succ⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.witness_exchangeable112
#print axioms PaperB.Overlap107.witness112
