module
public import Parameters50Replay

@[expose] public section

/-! For small supports the probability of including another edge is at most sixteen fifteenths of d/n. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace StepX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open DegreeY50 CountI50

def density (n d : ℕ) : ℝ := 16*d/(15*n)

lemma tickets (H : Data n d ℓ) (hm : 64*m ≤ n*d) :
    15*(n*d) ≤ 16*TicketsI50.tickets n d m := by
  have hu : 64*(d+1) ≤ n := by
    exact_mod_cast (show 64*((d:ℝ)+1) ≤ n by nlinarith [H.graph,H.high,H.hl])
  have h := Nat.mul_le_mul_right d hu
  rw [mul_assoc] at h
  unfold TicketsI50.tickets
  rw [mul_assoc (2:ℕ)]
  omega

theorem step (H : Data (Fintype.card V) d ℓ) (he : key x y ∉ F)
    (hm : 64*F.card ≤ Fintype.card V*d) :
    uniform d (contains (insert (key x y) F)) ≤
      density (Fintype.card V) d * uniform d (contains F) := by
  rw [ratio,ratio,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hu : 15*((Fintype.card V:ℝ)*d) ≤ 16*TicketsI50.tickets (Fintype.card V) d F.card :=
    by exact_mod_cast tickets H hm
  have ht := CountI50.compare he d
  rw [Nat.cast_mul] at ht
  have hp := H.hn
  have hd := H.hd
  rw [density,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [ht,mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (α:=ℝ) (completions d (insert (key x y) F)).card),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le d (deg F x))) hd.le)
      (Nat.cast_nonneg (α:=ℝ) (completions d F).card)]

theorem power (H : Data (Fintype.card V) d ℓ)
    (hm : 64*F.card ≤ Fintype.card V*d) (hF : F ⊆ GraphY50.all V) :
    uniform d (contains F) ≤ density (Fintype.card V) d ^ F.card := by
  induction F using Finset.induction_on with
  | empty =>
    rw [uniform,card_empty,pow_zero]
    have hf : (ensemble V d).filter (contains ∅) = ensemble V d :=
      filter_true_of_mem fun _ _ => empty_subset _
    rw [hf]
    exact div_self_le_one _
  | @insert e F he ih =>
    obtain ⟨hu,hF⟩ := insert_subset_iff.mp hF
    have hw := (ends hu).1
    rw [card_insert_of_notMem he] at hm ⊢
    have hm' : 64*F.card ≤ Fintype.card V*d := by omega
    rw [hw,pow_succ']
    exact (step H (x:=e.1) (y:=e.2) (by rwa [← hw]) hm').trans
      (mul_le_mul_of_nonneg_left (ih hm' hF) (by unfold density; positivity))

end StepX50
#print axioms StepX50.power
