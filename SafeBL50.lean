module
public import SimpleBL50

@[expose] public section

/-! Uniformly few slots fail either of the two safety tests. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace SafeBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open EdgeBL50 MoveBL50

omit [Fintype V] in
lemma size (hw : freq w = fun _ => d) (a : V) : (friends w a).card ≤ d+1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans_eq ?_))
  exact congrFun hw a

omit [Fintype V] in
lemma hits (hw : freq w = fun _ => d) (A : Finset V) :
    (univ.filter fun s => w s ∈ A).card = A.card*d := by
  have h : Set.MapsTo w ↑(univ.filter fun s => w s ∈ A) ↑A :=
    fun _ hs => (mem_filter.mp hs).2
  rw [card_eq_sum_card_fiberwise h,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  refine Eq.trans ?_ (congrFun hw a)
  unfold freq
  congr 1
  ext t
  simp
  exact fun h => h.symm ▸ ha

omit [Fintype V] in
lemma other (hw : freq w = fun _ => d) : freq (w ∘ mate) = fun _ => d :=
  (HistBE50.perm (Function.Involutive.toPerm mate back) w).trans hw

def safe (w : Slots m → V) (i : Fin m) := univ.filter (Safe w i)

omit [Fintype V] in
theorem count (hw : freq w = fun _ => d) (i : Fin m) :
    2*m ≤ (safe w i).card + 2*(d+1)*d := by
  let B := univ.filter (fun t => w t ∈ friends w (w (i,false)))
  let C := univ.filter (fun t => (w ∘ mate) t ∈ friends w (w (i,true)))
  have hb : B.card ≤ (d+1)*d := (hits hw _).trans_le (Nat.mul_le_mul_right _ (size hw _))
  have hc : C.card ≤ (d+1)*d := (hits (other hw) _).trans_le (Nat.mul_le_mul_right _ (size hw _))
  have h : univ ⊆ safe w i ∪ (B ∪ C) := by
    intro t _
    simp only [safe,B,C,mem_union,mem_filter,mem_univ,true_and,Safe,Function.comp_apply]
    tauto
  have ht := (card_le_card h).trans (card_union_le _ _)
  rw [card_univ,slots] at ht
  have hu := card_union_le B C
  rw [mul_assoc]
  omega

end SafeBL50
#print axioms SafeBL50.count
