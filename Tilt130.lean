module
public import Holder130
public import Cubic130
public import Ratio130

@[expose] public section

/-! Overlaps are negligible under any tilt bounded in second moment. No conditional uniformity of prescribed edges is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q k : ℕ} {ε : ℝ}

def bounded130 (d : ℕ) (X : ∀ n, space125 d n → ℝ) :=
  ∃ C : ℝ, ∀ᶠ n in evenSizes115 d, sq125 (pairLaw125 d n) (X n) ≤ C

theorem tilt130 (hd : 0 < d) (X : ∀ n, space125 d n → ℝ)
    (hX : bounded130 d X) (r : Fin k → ℕ) (v : ℕ) :
    Tendsto (fun n => ∑ σ, shifted126 (pairLaw125 d) X n σ *
      (bad129 (lengths129 r) d v n σ : ℝ)) (evenSizes115 d) (nhds 0) :=
  transfer130 (P := pairLaw125 d) (X := X)
    (b := fun n σ => (bad129 (lengths129 r) d v n σ : ℝ))
    (fun _ => (uniform_law125 _).nn) (fun _ _ => Nat.cast_nonneg _)
    hX (cubic130 hd r v) (overlap129 hd _ _)

def disjoint_law130 (d : ℕ) (P : ∀ n, space125 d n → ℝ) (a : ℕ → ℝ) :=
  ∀ (k : ℕ) (r : Fin k → ℕ),
    Tendsto (fun n => ∑ σ, P n σ * (systems128 (turn129 (lengths129 r)) d n σ : ℝ))
      (evenSizes115 d) (nhds ((∏ i : Fin k, (a i.val)^(r i)) * mult129 r))

theorem reduce130 (hd : 0 < d) (X : ∀ n, space125 d n → ℝ)
    (hX : bounded130 d X) {a : ℕ → ℝ}
    (hdj : disjoint_law130 d (shifted126 (pairLaw125 d) X) a) :
    mixed126 (evenSizes115 d) (shifted126 (pairLaw125 d) X) (counts127 d) a :=
  reduction129 _ _ fun k r => sum129 (hdj k r) (tilt130 hd X hX r)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt130
#print axioms PaperB.Overlap107.reduce130
