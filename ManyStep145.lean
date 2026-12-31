module
public import Deal145

@[expose] public section

/-! A union bound for adaptive failure events. If at least 2r vertices fail,
at least r failures are among the vertices with r or more still to be exposed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50
set_option maxHeartbeats 160000
variable {n d m : ℕ}

theorem prob_cast145 (P : Deals (Fin n) d m → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card:ℝ) / (Fintype.card (Deals (Fin n) d m):ℝ) := by
  have aux {A : Type} (T U : Fintype A) (R : A → Prop) (h₁ h₂ : DecidablePred R) :
      ((@Finset.filter A R h₁ (@univ A T)).card:ℝ) / @Fintype.card A T =
      ((@Finset.filter A R h₂ (@univ A U)).card:ℝ) / @Fintype.card A U := by
    rw [Subsingleton.elim T U, Subsingleton.elim h₁ h₂]
  exact aux _ _ P _ _

theorem early145 (T : Finset (Fin n)) {r : ℕ} (h : 2*r ≤ T.card) :
    ∃ S : Finset (Fin n), S ⊆ T ∧ S.card = r ∧ ∀ v ∈ S, v.val + r ≤ n := by
  let R (v : Fin n) := v.val + r ≤ n
  have hh : (T.filter (fun v => ¬R v)).card ≤ (range r).card := by
    refine card_le_card_of_injOn (fun v => n-1-v.val) ?_ ?_
    · intro v hv
      have hx := (mem_filter.mp hv).2
      unfold R at hx
      exact mem_range.mpr (by dsimp only; omega)
    intro u _ v _ huv
    apply Fin.ext
    dsimp only at huv
    omega
  rw [card_range] at hh
  have hcount := card_filter_add_card_filter_not R (s:=T)
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show r ≤ (T.filter R).card by omega)
  exact ⟨S,hS.trans (filter_subset _ _),hc,fun v hv => (mem_filter.mp (hS hv)).2⟩

theorem product145 {p : ℝ} (hp : 0 ≤ p) (P : Fin n → Deals (Fin n) d m → Prop)
    (r : ℕ) (h : ∀ v : Fin n, v.val + r ≤ n → ∀ S : Finset (Fin n), (∀ x ∈ S, x < v) →
      prob (fun e => (∀ x ∈ S, P x e) ∧ P v e) ≤ p * prob (fun e => ∀ x ∈ S, P x e))
    (S : Finset (Fin n)) (hs : ∀ v ∈ S, v.val + r ≤ n) :
    prob (fun e => ∀ x ∈ S, P x e) ≤ p^S.card := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [card_empty,pow_zero,prob_cast145]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  | insert v S hv ih =>
    have hn : v ∉ S := fun hh => lt_irrefl _ (hv v hh)
    have hh := h v (hs v (mem_insert_self _ _)) S hv
    have hm := mul_le_mul_of_nonneg_left (ih fun x hx => hs x (mem_insert_of_mem hx)) hp
    rw [card_insert_of_notMem hn,pow_succ']
    have he : (fun e => ∀ x ∈ insert v S, P x e) =
        (fun e => (∀ x ∈ S, P x e) ∧ P v e) := by
      funext e
      rw [forall_mem_insert,and_comm]
    rw [he]
    exact hh.trans hm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.prob_cast145
#print axioms PaperB.Overlap107.early145
#print axioms PaperB.Overlap107.product145
