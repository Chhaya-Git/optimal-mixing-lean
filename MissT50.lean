module
public import FinnerT50

@[expose] public section

/-! An empty set of successes and its Laplace transform. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace MissT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50

def miss (S : Finset E) (s : Bits E) := ∀ e ∈ S, s e = false

variable {e : E} {S : Finset E} {l : List E}

lemma clear (he : e ∈ S) (p : ℝ) :
    step p e (fun s => ind (miss S s)) =
      fun s => (1-p) * ind (miss (S.erase e) s) := by
  funext s
  have h₁ : ¬miss S (set s e true) := fun h => by simpa [BitsT50.set] using h e he
  have h₂ : miss S (set s e false) ↔ miss (S.erase e) s := by
    refine ⟨fun h k hk => ?_,fun h k hk => ?_⟩
    · obtain ⟨hd,hm⟩ := mem_erase.mp hk
      simpa [BitsT50.set,hd] using h k hm
    by_cases hke : k = e
    · simp [BitsT50.set,hke]
    simpa [BitsT50.set,hke] using h k (mem_erase.mpr ⟨hke,hk⟩)
  simp [step,ind_neg h₁,h₂]

lemma skip (he : e ∉ S) : FinnerT50.skip e (fun s => ind (miss S s)) := by
  intro s t h
  have ht : miss S s ↔ miss S t := by
    unfold miss
    exact forall_congr' fun k => forall_congr' fun hk =>
      by rw [h k (by rintro rfl; exact he hk)]
  simp [ht]

theorem probability (h : l.Nodup) (hS : ∀ e ∈ S, e ∈ l) (p : ℝ) (s : Bits E) :
    mean p l (fun t => ind (miss S t)) s = (1-p)^S.card := by
  induction l generalizing S with
  | nil =>
    have h₀ : S = ∅ := eq_empty_of_forall_notMem fun e he => by simpa using hS e he
    simp [h₀,mean,miss,ind]
  | cons e l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    by_cases he : e ∈ S
    · have ht : ∀ k ∈ S.erase e, k ∈ l := by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
        exact (List.mem_cons.mp (hS k h₂)).resolve_left h₁
      rw [mean,clear he,mul,ih hd ht,← card_erase_add_one he,pow_succ']
    have hl : ∀ k ∈ S, k ∈ l := fun k hk =>
      (List.mem_cons.mp (hS k hk)).resolve_left (by rintro rfl; exact he hk)
    have ha : step p e (fun t => ind (miss S t)) = fun t => ind (miss S t) := by
      funext t
      have hs (b : Bool) : ind (miss S (set t e b)) = ind (miss S t) :=
        skip he _ _ fun k hk => set_diff _ hk _
      simp only [step,hs]
      ring
    rw [mean,ha,ih hd hl]

lemma laplace (ha : 0 ≤ a) (ha' : a ≤ 1) : exp (-a) ≤ 1-a/2 := by
  apply le_of_mul_le_mul_right _ (exp_pos a)
  rw [← exp_add,neg_add_cancel,exp_zero]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp a)
    (by linarith : 0 ≤ 1-a/2)
  linarith only [ht,mul_nonneg ha (sub_nonneg.mpr ha')]

end MissT50
#print axioms MissT50.probability
#print axioms MissT50.laplace
