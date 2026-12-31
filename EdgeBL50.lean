module
public import Paired50Replay

@[expose] public section

/-! Endpoint words and simplicity tests on a subset of the pairs. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace EdgeBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

def mate (t : Slots m) : Slots m := (t.1,!t.2)

def link (w : Slots m → V) (i : Fin m) := key (w (i,false)) (w (i,true))

def code (w : Slots m → V) := univ.image (link w)

def Simple (w : Slots m → V) (S : Finset (Fin m)) :=
  (∀ i ∈ S, w (i,false) ≠ w (i,true)) ∧ Set.InjOn (link w) ↑S

def friends (w : Slots m → V) (a : V) :=
  insert a ((univ.filter (fun t => w t = a)).image (w ∘ mate))

lemma key_eq (h : key a b = key u v) : (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  rcases form a b with he|he <;> rcases form u v with hu|hu <;>
    rw [he,hu] at h <;> simp only [Prod.mk.injEq] at h <;> grind

lemma ends (w : Slots m → V) (t : Slots m) :
    key (w t) (w (mate t)) = link w t.1 := by
  rcases t with ⟨i,b⟩
  cases b
  · rfl
  exact EdgesT50.sym _ _

lemma back (t : Slots m) : mate (mate t) = t := by
  rcases t with ⟨i,b⟩
  cases b <;> rfl

lemma different (h : Simple w S) (ht : t.1 ∈ S) : w t ≠ w (mate t) := by
  rcases t with ⟨i,b⟩
  cases b
  · exact h.1 i ht
  exact (h.1 i ht).symm

lemma subset (h : Simple w univ) : code w ⊆ GraphY50.all V := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact GraphY50.mem.mpr (h.1 i hi)

lemma adjacent (hw : Simple w univ) :
    y ∈ (graphOf (code w)).nb x ↔ ∃ t, w t=x ∧ w (mate t)=y := by
  rw [edge_valid (subset hw)]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rcases key_eq hi with h|h
    · exact ⟨(i,false),h.1,h.2⟩
    exact ⟨(i,true),h.2,h.1⟩
  rintro ⟨t,rfl,rfl⟩
  exact mem_image.mpr ⟨t.1,mem_univ _,(ends w t).symm⟩

omit [Fintype V] in
lemma friend (w : Slots m → V) (t : Slots m) :
    w (mate t) ∈ friends w (w t) :=
  mem_insert.mpr <| Or.inr <| mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

lemma fresh (h : u ∉ friends w a) (j : Fin m) : key a u ≠ link w j := by
  intro e
  rcases key_eq e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h (friend w (j,false))
  exact h (friend w (j,true))

end EdgeBL50
#print axioms EdgeBL50.adjacent
#print axioms EdgeBL50.fresh
