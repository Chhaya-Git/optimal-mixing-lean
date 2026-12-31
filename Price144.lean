module
public import Defs144

@[expose] public section

/-! A single non-neighbour event works simultaneously throughout the
window. Its threshold depends on the offset A but not the palette. -/
noncomputable section
namespace PaperB.Overlap107
open Real ScopeH50
set_option maxHeartbeats 1500000

def price144 (A : ℝ) := 10 + 2*exp (A+4)

theorem price_params144 {n d : ℕ} {ℓ A : ℝ} (D : Data n d ℓ)
    (ha : 0 ≤ A) (hp : price144 A ≤ ℓ/4) (ht : ℓ/2 ≤ ℓ - 2*log ℓ - A - 1) :
    AvoidH50.Params n d ℓ ((ℓ - 2*log ℓ - A - 1)*n/d)
      (ℓ - 2*log ℓ - A - 1) (price144 A) 1 := by
  have hd := D.hd
  have hn := D.hn
  have hl := D.hℓ
  have ht' : 0 ≤ ℓ - 2*log ℓ - A - 1 := by linarith only [ht,hl]
  refine ⟨div_nonneg (mul_nonneg ht' hn.le) hd.le,?_,?_,by unfold price144; positivity,
    hp,zero_le_one,?_,?_⟩
  · have hu : ℓ - 2*log ℓ - A - 1 ≤ 2*ℓ := by
      linarith only [log_nonneg (show 1 ≤ ℓ by linarith only [D.hl]),ha,hl]
    rw [scale,←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hu hn.le).trans_eq (by ring)) hd.le
  · field_simp
  · unfold price144
    linarith only [exp_pos (A+4)]
  have he : n * exp (-(ℓ - 2*log ℓ - A - 1 - 2 - 1)) = exp (A+4)*ScopeH50.size n d ℓ := by
    rw [show -(ℓ - 2*log ℓ - A - 1 - 2 - 1) = A+4+(log ℓ+log ℓ)-ℓ by ring,
      exp_sub,exp_add,exp_add (log ℓ),exp_log hl,D.log,ScopeH50.size,scale]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by unfold price144; linarith only)
    (by linarith only [D.size_one])

theorem price_event144 {V : Type} [Fintype V] {d : ℕ} {ℓ A : ℝ}
    (D : Data (Fintype.card V) d ℓ)
    (ha : 0 ≤ A) (hp : price144 A ≤ ℓ/4) (ht : ℓ/2 ≤ ℓ - 2*log ℓ - A - 1) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬ AvoidH50.Good G ((ℓ - 2*log ℓ - A - 1)*Fintype.card V/d)
        (price144 A * ScopeH50.size (Fintype.card V) d ℓ)) ≤ exp (-ScopeH50.size (Fintype.card V) d ℓ) :=
  NonneighborsH50.estimate D (price_params144 D ha hp ht)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.price_params144
#print axioms PaperB.Overlap107.price_event144
