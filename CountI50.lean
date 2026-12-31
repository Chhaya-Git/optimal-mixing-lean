module
public import MoveI50

@[expose] public section

/-! Double count recoverable switches between regular completions. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace CountI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketsI50

def completions (d : ℕ) (F : Links V) :=
  (SliceY50.regular V d).filter fun D => F ⊆ D

lemma mem : D ∈ completions d F ↔ D ∈ SliceY50.regular V d ∧ F ⊆ D := mem_filter

theorem compare (hn : key a b ∉ F) (d : ℕ) :
    (tickets (Fintype.card V) d F.card : ℝ) * (completions d (insert (key a b) F)).card ≤
      (↑((d - deg F a)*d):ℝ) * (completions d F).card := by
  have hf : ∀ D ∈ completions d (insert (key a b) F),
      tickets (Fintype.card V) d F.card ≤ (forward F a b D).card := by
    intro D hD
    obtain ⟨hD,hF⟩ := mem.mp hD
    exact lower hD (insert_subset_iff.mp hF).2 _ _
  have hu : ∀ D ∈ completions d F,
      (TicketsI50.reverse F a b D).card ≤ (d - deg F a)*d := by
    intro D hD
    exact (upper (mem.mp hD).1 (mem.mp hD).2 a b).le
  have ht : ∀ D ∈ completions d (insert (key a b) F), ∀ e ∈ forward F a b D,
      MoveI50.change a b D e ∈ completions d F ∧
      e ∈ TicketsI50.reverse F a b (MoveI50.change a b D e) ∧
      MoveI50.undo a b (MoveI50.change a b D e) e = D ∧ (1:ℝ) ≤ 1 := by
    rintro D hD ⟨x,y⟩ he
    obtain ⟨hD,hF⟩ := mem.mp hD
    obtain ⟨hab,hF⟩ := insert_subset_iff.mp hF
    have hv := (SliceY50.mem.mp hD).1
    have hr := ReadyI50.ready hv hF hab hn he
    exact ⟨mem.mpr ⟨MoveI50.regular hr hD,MoveI50.keep hr hF⟩,
      MoveI50.ticket hr hv hF,MoveI50.inverse hr,le_rfl⟩
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (ActionsZ50.compare (w:=fun _ => 1) (fun _ => zero_le_one) _ _ hf hu
      (MoveI50.change a b) (MoveI50.undo a b) ht)

end CountI50
#print axioms CountI50.compare
