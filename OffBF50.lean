module
public import MatchBF50

@[expose] public section

/-! Off-diagonal labels with equal multiplicity give equal stub totals. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace OffBF50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ}

open SlotsBF50 MatchBF50

abbrev Labels (I : Type*) := {a : I × I // a.1 ≠ a.2}

def send (w : Fin m → Labels I) := pairs m I (Subtype.val ∘ w)

omit [Fintype I] in
lemma injective : Function.Injective (send (m:=m) (I:=I)) := by
  intro a b h
  exact funext fun j => Subtype.ext (congrFun ((pairs m I).injective h) j)

omit [Fintype I] in
lemma proper (w : Fin m → Labels I) : allowed (· ≠ ·) (send w) :=
  fun j => (w j).2

lemma labels (I : Type*) [Fintype I] :
    Fintype.card (Labels I) = Fintype.card I * (Fintype.card I-1) := by
  have hs (i : I) : ∑ j : I, (if i ≠ j then (1:ℕ) else 0) = Fintype.card I-1 := by
    rw [sum_boole,show (univ.filter fun j => i ≠ j) = univ.erase i by ext; simp [ne_comm]]
    simp
  change Fintype.card {a : I × I // a.1 ≠ a.2} = _
  rw [Fintype.card_subtype]
  have ht := sum_boole (R:=ℕ) (fun a : I × I => a.1 ≠ a.2) univ
  rw [Nat.cast_id] at ht
  rw [← ht,Fintype.sum_prod_type]
  simp only [hs,sum_const,smul_eq_mul,card_univ]

lemma left (i : I) : ∑ a : Labels I, (if a.1.1 = i then 1 else 0) = Fintype.card I-1 := by
  let e : {a : Labels I // a.1.1 = i} ≃ {j : I // i ≠ j} := by
    refine ⟨fun a => ⟨a.1.1.2,?_⟩,fun a => ⟨⟨(i,a.1),a.2⟩,rfl⟩,?_,fun _ => rfl⟩
    · exact fun h => a.1.2 (a.2.trans h)
    intro a
    exact Subtype.ext (Subtype.ext (Prod.ext a.2.symm rfl))
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_subtype]
  rw [show (univ.filter fun j => i ≠ j) = univ.erase i by ext; simp [ne_comm]]
  simp

lemma right (i : I) : ∑ a : Labels I, (if a.1.2 = i then 1 else 0) = Fintype.card I-1 := by
  let e : Labels I ≃ Labels I := ⟨fun a => ⟨a.1.swap,Ne.symm a.2⟩,
    fun a => ⟨a.1.swap,Ne.symm a.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sum_comp e (fun a : Labels I => if a.1.1 = i then (1:ℕ) else 0)).trans (left i)

lemma collect_nat (g : X → I) (p : I → ℕ) : ∑ x, p (g x) = ∑ i, p i * freq g i := by
  rw [← sum_fiberwise univ g (fun x => p (g x))]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ x ∈ univ.filter (fun x => g x = i), p (g x) = p i :=
    fun _ hx => by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]
  rfl

lemma balanced (w : Fin m → Labels I) (hw : freq w = fun _ => t) (i : I) :
    freq (send w) i = 2*(Fintype.card I-1)*t := by
  rw [by_pairs]
  change (∑ j : Fin m, ((if (w j).1.1 = i then 1 else 0) + if (w j).1.2 = i then 1 else 0)) = _
  let F := fun a : Labels I => (if a.1.1 = i then 1 else 0) + (if a.1.2 = i then 1 else 0)
  change (∑ x, F (w x)) = _
  rw [collect_nat,hw,← sum_mul]
  simp only [F,sum_add_distrib,left,right]
  ring

end OffBF50
#print axioms OffBF50.balanced
