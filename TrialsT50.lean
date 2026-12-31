module
public import ExposeT50

@[expose] public section

/-! The cost of a proposal with many failing centres and a
union bound for any finite collection of proposals. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace TrialsT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 EdgesT50 HolesT50 MissT50 CentresT50 ExposeT50
variable [Fintype V] [Fintype C]
  {σ : V → C} {T W : Finset V} {u A z : ℝ}

theorem proposal (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hpu : exp (-u) ≤ 1-p)
    (ha : 0 ≤ A) (hR : 2*A+2 < R) (hz : 4*z ≤ exp (-R)*Fintype.card C)
    (h : W ⊆ T) {B : Sample V → Prop}
    (hb : ∀ s, B s → ∃ α : V → C → ℝ,
      (∀ v ∈ W, expense α T u A R v) ∧ (∀ v ∈ W, ∀ i, 0 ≤ α v i) ∧
      ∀ t, B t → same T s t → ∀ v ∈ W,
        (∑ i, exp (-α v i) * ind (miss (holes σ T (v,i)) t)) ≤ z) :
    prob p B ≤ exp (-(exp A * (W.card*z))/2) := by
  refine expose hp hp' T (exp_pos _).le ?_
  intro s hs t _
  obtain ⟨α,he,hα,ht⟩ := hb s hs
  exact tail hp hp' hu hpu ha hR hz h he hα
    (fun r hr => ht r hr.1 hr.2) t

lemma fin_sum (p : ℝ) (l : List E) (f : I → Bits E → ℝ) (S : Finset I) (s : Bits E) :
    mean p l (fun t => ∑ i ∈ S, f i t) s = ∑ i ∈ S, mean p l (f i) s := by
  induction S using Finset.induction_on with
  | empty => simp [BitsT50.const]
  | @insert i S hi ih =>
    simp only [sum_insert hi,BitsT50.add,ih]

theorem union (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset I)
    {B : Sample V → Prop} {f : I → Sample V → Prop}
    (h : ∀ s, B s → ∃ i ∈ S, f i s) :
    prob p B ≤ ∑ i ∈ S, prob p (f i) := by
  have ht (s : Sample V) : ind (B s) ≤ ∑ i ∈ S, ind (f i s) := by
    by_cases hb : B s
    · obtain ⟨i,hi,he⟩ := h s hb
      rw [ind_pos hb,← ind_pos he]
      exact single_le_sum (f:=fun i => ind (f i s)) (fun i _ => ind_nonneg _) hi
    rw [ind_neg hb]
    exact sum_nonneg fun _ _ => ind_nonneg _
  unfold prob
  exact (mono hp hp' ht _ _).trans_eq (fin_sum _ _ (fun i t => ind (f i t)) _ _)

end TrialsT50
#print axioms TrialsT50.proposal
#print axioms TrialsT50.union
