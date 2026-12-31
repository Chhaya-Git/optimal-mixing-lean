module
public import SafeBL50

@[expose] public section

/-! Double-count the safe transpositions between two successive simplicity tests. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50
namespace PrefixBL50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open EdgeBL50 MoveBL50

def words (V : Type*) [Fintype V] (d m : ℕ) := slice (Slots m) (fun _ : V => d)

def tested (V : Type*) [Fintype V] (d : ℕ) (S : Finset (Fin m)) :=
  (words V d m).filter (fun w => Simple w S)

def transitions (V : Type*) [Fintype V] (d : ℕ) (S : Finset (Fin m)) (i : Fin m) :=
  (tested V d S).sigma (fun w => SafeBL50.safe w i)

lemma mem : w ∈ tested V d S ↔ freq w = (fun _ => d) ∧ Simple w S := by
  rw [tested,mem_filter,words,HistBE50.mem]

lemma count (V : Type*) [Fintype V] (d : ℕ) (S : Finset (Fin m)) (i : Fin m) :
    (tested V d S).card*(2*m - 2*(d+1)*d) ≤ (transitions V d S i).card := by
  rw [transitions,card_sigma,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun w hw => ?_
  have h := SafeBL50.count (mem.mp hw).1 i
  omega

lemma switch (V : Type*) [Fintype V] (d : ℕ) (hi : i ∉ S) :
    (transitions V d S i).card ≤ (tested V d (insert i S)).card*(2*m) := by
  let F := fun p : (Σ _ : Slots m → V, Slots m) => (move p.1 i p.2,p.2)
  have hf : Function.Injective F := by
    rintro ⟨w,t⟩ ⟨b,s⟩ he
    obtain ⟨h,rfl⟩ := Prod.mk.inj he
    exact congrArg (fun g => Sigma.mk g t)
      ((twice w i t).symm.trans ((congrArg (fun g => move g i t) h).trans (twice b i t)))
  rw [← slots,← card_univ,← card_product]
  refine card_le_card_of_injOn F ?_ hf.injOn
  rintro ⟨w,t⟩ hw
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp hw
  obtain ⟨hf,hs⟩ := mem.mp h₁
  exact mem_product.mpr ⟨mem.mpr ⟨(law _ _ _).trans hf,
    SimpleBL50.after (mem_filter.mp h₂).2 hs hi⟩,mem_univ _⟩

theorem step (V : Type*) [Fintype V] (d : ℕ) (hi : i ∉ S) :
    (tested V d S).card*(2*m - 2*(d+1)*d) ≤ (tested V d (insert i S)).card*(2*m) :=
  (count V d S i).trans (switch V d hi)

end PrefixBL50
#print axioms PrefixBL50.step
