module
public import EdgeBL50

@[expose] public section

/-! Swap one slot with the second slot of the pair currently under inspection. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace MoveBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open EdgeBL50

def move (w : Slots m → V) (i : Fin m) (t : Slots m) :=
  w ∘ Equiv.swap (i,true) t

def Safe (w : Slots m → V) (i : Fin m) (t : Slots m) :=
  w t ∉ friends w (w (i,false)) ∧ w (mate t) ∉ friends w (w (i,true))

omit [Fintype V] in
lemma twice (w : Slots m → V) (i : Fin m) (t : Slots m) : move (move w i t) i t = w := by
  funext s; simp [move]

omit [Fintype V] in
lemma law (w : Slots m → V) (i : Fin m) (t : Slots m) :
    freq (move w i t) = freq w := HistBE50.perm _ _

omit [Fintype V] in
lemma different (h : Safe w i t) : t.1 ≠ i := by
  rintro rfl
  apply h.1
  rcases t with ⟨j,b⟩
  cases b
  · exact mem_insert_self _ _
  exact friend w (j,false)

omit [Fintype V] in
lemma ne (h : u ∉ friends w a) : a ≠ u := by
  rintro rfl; exact h (mem_insert_self _ _)

omit [Fintype V] in
lemma keep (h : j ≠ i) (ht : j ≠ t.1) (b : Bool) :
    move w i t (j,b) = w (j,b) := by
  rw [move,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => h (congrArg Prod.fst e)
  exact fun e => ht (congrArg Prod.fst e)

lemma first (h : Safe w i t) : link (move w i t) i = key (w (i,false)) (w t) := by
  have hn : (i,false) ≠ t := fun e => different h (congrArg Prod.fst e.symm)
  rw [link,move,Function.comp_apply,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by simp) hn]

lemma second (h : Safe w i t) :
    link (move w i t) t.1 = key (w (i,true)) (w (mate t)) := by
  have hu : mate t ≠ t := by
    rcases t with ⟨j,b⟩
    cases b <;> simp [mate]
  have hn : mate t ≠ (i,true) := fun e => different h (congrArg Prod.fst e)
  rw [← EdgeBL50.ends _ t,move,Function.comp_apply,Function.comp_apply,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hn hu]

lemma old (h : j ≠ i) (ht : j ≠ t.1) :
    link (move w i t) j = link w j := by
  rw [link,keep h ht,keep h ht];rfl

lemma separate (h : Safe w i t) (hs : Simple w S) (ht : t.1 ∈ S) :
    link (move w i t) i ≠ link (move w i t) t.1 := by
  rw [first h,second h]
  intro e
  rcases EdgeBL50.key_eq e with e|e
  · exact EdgeBL50.different hs ht e.2
  exact h.1 (e.2.symm ▸ friend w (i,false))

end MoveBL50
#print axioms MoveBL50.separate
