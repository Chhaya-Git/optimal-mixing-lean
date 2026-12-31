module
public import SpacingBand140
public import SpacingDensity140
public import SpacingEdges140

@[expose] public section

/- Joint source Main84.lean from lean84, renaming local imports for the combined replay. -/
/-! Integer spacing in the band of Paper B, §6. -/
noncomputable section
namespace PaperB.Draw84
open Real

open scoped PaperB.ComparedNumerals in
/-- Positions in the band lying strictly between the two rate tests.
These are potential exceptions, irrespective of graph behaviour. -/
def BetweenTests (d q : ℕ) : Prop :=
  0 < d ∧ 2 ≤ q ∧ 100 ≤ log (d:ℝ) ∧
  |(d:ℝ) / q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 ∧
  -(1/(q:ℝ)) < rate d q ∧ rate d q < exp (-(log (d:ℝ))^2/10)

theorem between_candidate {d q : ℕ} (h : BetweenTests d q) : Candidate d q := by
  obtain ⟨hd,hq,hl,hb,hlo,hhi⟩ := h
  exact ⟨band_room hd hq hl hb,abs_lt.mpr ⟨hlo,hhi.trans_le (band_small hd hq hl hb)⟩⟩

theorem one_palette (d : ℕ) : Set.Subsingleton {q | BetweenTests d q} :=
  fun _ h _ h' => unique_palette d (between_candidate h) (between_candidate h')

theorem one_degree (q : ℕ) : Set.Subsingleton {d | BetweenTests d q} :=
  fun _ h _ h' => unique_degree q (between_candidate h) (between_candidate h')

/-- Among degrees with log d ≥ 100 the number not decided by the rate tests
is at most 2D/log D, for an upper endpoint D. -/
theorem exceptional_degrees (D : ℕ) (hD : 100 ≤ log (D:ℝ)) :
    letI := Classical.propDecidable
    (((Finset.range (D+1)).filter (fun d => ∃ q, BetweenTests d q)).card : ℝ) ≤
      2*(D:ℝ)/log (D:ℝ) := by
  classical
  apply count_degrees_bound D _ hD
  intro d hd
  obtain ⟨hle,q,h⟩ := Finset.mem_filter.mp hd
  have hc := between_candidate h
  obtain ⟨hd,hq,hl,hb,_⟩ := h
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hle),hd,hl,q,hc,band_lower hd hq hl hb⟩

end PaperB.Draw84
#print axioms PaperB.Draw84.p_eq_surjective_fraction
#print axioms PaperB.Draw84.one_step
#print axioms PaperB.Draw84.one_palette
#print axioms PaperB.Draw84.one_degree
#print axioms PaperB.Draw84.exceptional_degrees
