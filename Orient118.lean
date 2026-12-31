module
public import Opposite115

@[expose] public section

/-! Oppositely labelled pairs are determined by their unoriented
types and one choice of orientation for each pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {I J A B : Type} {R : A → A} {L : B × Bool ↪ A}

def orient118 (e : J × Bool ≃ I) (L : B × Bool ↪ A) (g : J → B) (s : J → Bool)
    (i : I) :=
  let p := e.symm i
  L (g p.1, if p.2 then !(s p.1) else s p.1)

theorem orient_opp118 (e : J × Bool ≃ I) (hL : ∀ b u, R (L (b,u)) = L (b,!u))
    (g : J → B) (s : J → Bool) : opp115 e R (orient118 e L g s) := by
  intro j
  simp [orient118,hL]

theorem orient_inj118 (e : J × Bool ≃ I) (L : B × Bool ↪ A) :
    Function.Injective (fun p : (J → B) × (J → Bool) => orient118 e L p.1 p.2) := by
  intro p p' he
  have h (j : J) : (p.1 j,p.2 j) = (p'.1 j,p'.2 j) := by
    apply L.injective
    simpa [orient118] using congrFun he (e (j,false))
  exact Prod.ext (funext fun j => congrArg Prod.fst (h j))
    (funext fun j => congrArg Prod.snd (h j))

theorem orient_hist118 [Fintype J] [Fintype I] (e : J × Bool ≃ I) (L : B × Bool ↪ A)
    (g : J → B) (s : J → Bool) (b : B) (u : Bool) :
    hist115 (orient118 e L g s) (L (b,u)) = hist115 g b := by
  have hw {U V : Type} [Fintype U] (w : U → V) (v : V) :
      hist115 w v = ∑ i, (if w i = v then 1 else 0 : ℕ) := by simp [hist115]
  rw [hw,hw,←Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases hs : s j <;> cases u <;> simp [orient118,hs]

theorem orient_exists118 (e : J × Bool ≃ I) (hL : ∀ b u, R (L (b,u)) = L (b,!u))
    {f : I → A} (ho : opp115 e R f) (hs : ∀ i, f i ∈ Set.range L) :
    ∃ g s, f = orient118 e L g s := by
  have h (j : J) : ∃ w : B × Bool, L w = f (e (j,false)) := hs _
  choose w hw using h
  refine ⟨fun j => (w j).1,fun j => (w j).2,ho.ext (orient_opp118 e hL _ _) ?_⟩
  intro j
  simpa [orient118] using (hw j).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.orient_opp118
#print axioms PaperB.Overlap107.orient_inj118
#print axioms PaperB.Overlap107.orient_hist118
#print axioms PaperB.Overlap107.orient_exists118
