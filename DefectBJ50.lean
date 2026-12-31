module
public import BridgeBI50
public import Paired50Replay

@[expose] public section

/-! Use the least number of monochromatic edges as the cost to repair a pairing. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 CellBI50
namespace DefectBJ50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

def bad (e : Deals V d m) (g : V → I) :=
  (univ : Finset (Fin m)).filter (fun j => g (source e (j,false)) = g (source e (j,true)))

variable [Nonempty I]

def defects (I : Type*) [Fintype I] [Nonempty I] (e : Deals V d m) :=
  (univ : Finset (V → I)).inf' univ_nonempty (fun g => (bad e g).card)

lemma le (e : Deals V d m) (g : V → I) : defects I e ≤ (bad e g).card :=
  Finset.inf'_le _ (mem_univ g)

lemma obtain_min (I : Type*) [Fintype I] [Nonempty I] (e : Deals V d m) :
    ∃ g : V → I, defects I e = (bad e g).card := by
  obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' (s:=(univ : Finset (V → I))) univ_nonempty
    (fun g => (bad e g).card)
  exact ⟨g,hg⟩

lemma unchanged {A B : Type*} (e : A ≃ B) {x : A} {y z : B} (hy : e x ≠ y) (hz : e x ≠ z) :
    CellBI50.flip y z e x = e x := by
  rw [CellBI50.flip,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hy hz]

omit [Fintype V] [Fintype I] [Nonempty I] in
lemma affected (e : Deals V d m) (y z : V × Fin d) (g : V → I) :
    bad e g ⊆ insert (e.symm y).1 (insert (e.symm z).1 (bad (flip y z e) g)) := by
  intro j hj
  by_cases hy : j = (e.symm y).1
  · exact mem_insert.mpr (Or.inl hy)
  by_cases hz : j = (e.symm z).1
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl hz)))
  have he (b : Bool) : source (flip y z e) (j,b) = source e (j,b) := by
    have hv : e (j,b) ≠ y :=
      fun h => hy (congrArg Prod.fst ((e.eq_symm_apply).mpr h))
    have hw : e (j,b) ≠ z :=
      fun h => hz (congrArg Prod.fst ((e.eq_symm_apply).mpr h))
    rw [source,unchanged e hv hw]
    rfl
  refine mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))))
  rw [he,he]
  exact (mem_filter.mp hj).2

theorem change (I V : Type*) [Fintype V] [Fintype I] [Nonempty I] (d m : ℕ) :
    changes (fun e : Deals V d m => (defects I e:ℝ)) := by
  intro e y z
  obtain ⟨g,hg⟩ := obtain_min I (flip y z e)
  have h : defects I e ≤ defects I (flip y z e)+2 := by
    rw [hg]
    refine (le e g).trans ((card_le_card (affected e y z g)).trans ?_)
    refine (card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ (card_insert_le _ _)
  dsimp only
  exact_mod_cast h

variable {u v : ℝ}

theorem tail (I : Type*) [Fintype I] [Nonempty I]
    (h : Fintype.card V*d = 2*m) (hr : 0 ≤ a) (hu : a ≤ 1/4)
    (hl : exp (-b) ≤ prob (fun e : Deals V d m => (defects I e:ℝ) ≤ u)) :
    prob (fun e : Deals V d m => v < (defects I e:ℝ)) ≤
      exp (b+16*(Fintype.card V:ℝ)*d*a^2+a*(u-v)) := by
  let P := fun e : Deals V d m => (defects I e:ℝ) ≤ u
  let Q := fun e : Deals V d m => v < (defects I e:ℝ)
  have ht := BridgeBI50.bridge (b:=b) (u:=u) (v:=v) (change I V d m) hr hu (Fintype.equivOfCardEq (size h))
    P Q (fun _ he => he) (fun _ he => le_of_lt he)
  rw [slots,← h,Nat.cast_mul,← mul_assoc] at ht
  refine le_trans ?_ (ht ?_)
  · change prob Q ≤ _
    unfold prob
    apply le_of_eq
    congr 3
    · ext; simp
    exact Subsingleton.elim _ _
  · change exp (-b) ≤ prob P at hl
    refine hl.trans_eq ?_
    unfold prob
    congr 3
    · ext; simp
    exact Subsingleton.elim _ _

end DefectBJ50
#print axioms DefectBJ50.change
#print axioms DefectBJ50.tail
