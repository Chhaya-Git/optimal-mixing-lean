module
public import CentresT50

@[expose] public section

/-! Condition on the exterior of a proposed set by reordering the
finite average. No assumption on the validity of the proposal enters
the law of the internal edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace ExposeT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 EdgesT50

lemma support {f g : Bits E → ℝ} (p : ℝ) (l : List E) (s : Bits E)
    (h : ∀ t, (∀ e, e ∉ l → s e = t e) → f t = g t) :
    mean p l f s = mean p l g s := by
  induction l generalizing f g with
  | nil => exact h s (fun _ _ => rfl)
  | cons e l ih =>
    refine ih fun t ht => ?_
    have he (b : Bool) : f (set t e b) = g (set t e b) := by
      refine h _ fun k hk => ?_
      simp only [List.mem_cons,not_or] at hk
      rw [set_diff _ hk.1 _,ht k hk.2]
    simp only [step,he]

lemma order {A B : Finset E} (h : A ⊆ B) :
    B.toList.Perm (A.toList ++ (B \ A).toList) := by
  have hd : (A.toList ++ (B \ A).toList).Nodup := by
    refine List.nodup_append.mpr ⟨A.nodup_toList,nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (mem_sdiff.mp (mem_toList.mp hb)).2 (mem_toList.mp ha)
  exact List.perm_of_nodup_nodup_toFinset_eq B.nodup_toList hd
    (by rw [List.toFinset_append,toList_toFinset,toList_toFinset,toList_toFinset,
      union_sdiff_of_subset h])

variable [Fintype V]

def same (T : Finset V) (s t : Sample V) := ∀ e, e ∉ keys T → s e = t e

def prob (p : ℝ) (B : Sample V → Prop) :=
  mean p (keys (univ : Finset V)).toList (fun t => ind (B t)) (fun _ => false)

theorem expose (hp : 0 ≤ p) (hp' : p ≤ 1) (T : Finset V) {B : Sample V → Prop}
    {z : ℝ} (hz : 0 ≤ z)
    (hb : ∀ s, B s → ∀ t, same T t s →
      mean p (keys T).toList (fun r => ind (B r ∧ same T s r)) t ≤ z) :
    prob p B ≤ z := by
  rw [prob,perm p (order (EdgesT50.subset T)),BitsT50.append]
  refine le_trans (mono hp hp' (g:=fun _ => z) ?_ _ _) (const p _ _ _).le
  intro t
  by_cases h : ∃ s, B s ∧ same T t s
  · obtain ⟨s,hs,he⟩ := h
    refine le_trans (support p _ t ?_).le (hb s hs t he)
    intro r hr
    have ht : same T s r := fun e hen =>
      (he e hen).symm.trans (hr e (by simpa using hen))
    simp [ht]
  refine le_trans (support p _ t (g:=fun _ => 0) ?_).le ((const _ _ _ _).le.trans hz)
  intro r hr
  exact ind_neg (fun hb => h ⟨r,hb,fun e hen => hr e (by simpa using hen)⟩)

end ExposeT50
#print axioms ExposeT50.expose
