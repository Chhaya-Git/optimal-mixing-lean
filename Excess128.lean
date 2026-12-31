module
public import Over128
public import Free128

@[expose] public section

/-! Every class on v vertices prescribing at least v+1 pairs has negligible expected size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {A : Type} [Fintype A] {d v : ℕ}

theorem excess128 (hd : 0 < d)
    (s : ∀ n, Finset (system128 A (Fin n) d))
    (hs : ∀ n, ∀ x ∈ s n, (sites128 x).card = v)
    (t : ∀ n, ↥(s n) → (Fin (v+1) × Bool ↪ Fin n × Fin d)) :
    Tendsto (fun n : ℕ => ∑ σ, pairLaw125 d n σ * (overCount128 t n σ : ℝ))
      (evenSizes115 d) (nhds 0) := by
  apply over128 hd (C := ((v*d^2)^(Fintype.card A) : ℕ))
  refine Eventually.of_forall fun n => ?_
  rw [Fintype.card_coe,mul_comm]
  exact_mod_cast free128 (s n) (hs n)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.excess128
