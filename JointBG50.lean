module
public import ClassBG50

@[expose] public section

/-! Uniform marginals of arbitrary balanced overlaps. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace JointBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open DrawO50

def overlap (g : V → I × I) (t : ℕ) :=
  (freq (Prod.fst ∘ g) = fun _ => t) ∧
  (freq (Prod.snd ∘ g) = fun _ => t)

def flat (k : ℕ) (pick : I × I → I) (p : I × I → ℝ) :=
  ∀ i, ∑ j, (if pick j = i then p j else 0) = 1/(k:ℝ)

structure Profile (p : I × I → ℝ) : Prop where
  law : Law p
  row : flat (Fintype.card I) Prod.fst p
  col : flat (Fintype.card I) Prod.snd p

lemma marginal (g : V → I × I) (pick : I × I → I)
    (hn : 0 < Fintype.card V) (hs : Fintype.card I*t = Fintype.card V)
    (h : freq (pick ∘ g) = fun _ => t) :
    flat (Fintype.card I) pick (empirical (freq g) (Fintype.card V)) := by
  have ht : 0 < t := Nat.pos_of_mul_pos_left (hs.symm ▸ hn)
  intro i
  have he := HistBE50.collect g (fun j => if pick j = i then 1 else 0)
  change (∑ x, if (pick ∘ g) x = i then (1:ℝ) else 0) = _ at he
  rw [← HistBE50.cast,h] at he
  rw [show 1/(Fintype.card I:ℝ) = (t:ℝ)/Fintype.card V by
    rw [← hs,Nat.cast_mul]; field_simp,he,sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : pick j = i <;> simp [e,empirical]

lemma profile (g : V → I × I)
    (hn : 0 < Fintype.card V) (hs : Fintype.card I*t = Fintype.card V)
    (h : overlap g t) : Profile (empirical (freq g) (Fintype.card V)) :=
  ⟨ModeBE50.law (HistBE50.total g) hn,marginal _ _ hn hs h.1,marginal _ _ hn hs h.2⟩

lemma Profile.small {p : I × I → ℝ} (h : Profile p) (i : I × I) :
    p i ≤ 1/(Fintype.card I:ℝ) := by
  rw [← h.row i.1]
  refine le_trans ?_ (single_le_sum (f:=fun j : I × I => if j.1 = i.1 then p j else 0)
    (fun j _ => by split <;> simp [h.law.nonneg]) (mem_univ i))
  simp

end JointBG50
#print axioms JointBG50.profile
