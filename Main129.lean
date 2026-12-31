module
public import Bad129
public import Conversion129

@[expose] public section

/-! The full collection of ordinary mixed factorial moments for the configuration model. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {B : Type} [Fintype B] {d q : ℕ} {ε : ℝ}

theorem overlap129 (hd : 0 < d) (j : B → ℕ) (v : ℕ) :
    Tendsto (fun n => ∑ σ, pairLaw125 d n σ * (bad129 j d v n σ : ℝ))
      (evenSizes115 d) (nhds 0) :=
  bad_limit129 j _ (fun _ => (uniform_law125 _).nn) (uniform_sparse129 d) hd v

theorem ordinary129 (hd : 0 < d) : ordinary127 d := by
  apply reduction129
  intro k r
  rw [←factor129,div_mul_cancel₀ _ (mult_pos129 r).ne']
  exact sum129 (disjoint128 (turn129 (lengths129 r)) hd) (overlap129 hd _)

theorem data_of129 (hd : 0 < d) (hr : limitRatio126 d q ε)
    (hp : planted127 d q ε) : data125 d q ε :=
  data_of127 hr (ordinary129 hd) hp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.overlap129
#print axioms PaperB.Overlap107.ordinary129
#print axioms PaperB.Overlap107.data_of129
