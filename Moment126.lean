module
public import Mixed126

@[expose] public section

/-! The second moment of the normalized pairing count is exactly the ratio of its two raw moments. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q n : ℕ} {ε : ℝ} {Y : ∀ n, space125 d n → ℕ → ℕ}

def ratio126 (d q : ℕ) (ε : ℝ) (n : ℕ) :=
  if h : Even (n*d) then moment118 (deal125 h) q ε 2 /
    (moment118 (deal125 h) q ε 1)^2 else 0

theorem uniform_square126 {V J : Type} [Fintype V] (e : J × Bool ≃ V × Fin d)
    (q : ℕ) (ε : ℝ) (f : Fintype (Equiv.Perm (V × Fin d))) :
    @sq125 _ f (@uniformWeight125 _ f)
      (fun σ => balancedCount118 e σ q ε / moment118 e q ε 1) =
      moment118 e q ε 2 / (moment118 e q ε 1)^2 := by
  have h : f = Equiv.instFintype := Subsingleton.elim _ _
  rw [h]
  unfold sq125 uniformWeight125
  simp only [div_pow,←mul_sum,←sum_div]
  unfold moment118
  ring

theorem exact_ratio126 (d q : ℕ) (ε : ℝ) (n : ℕ) :
    sq125 (pairLaw125 d n) (normalized125 d q ε n) = ratio126 d q ε n := by
  by_cases h : Even (n*d)
  · have he : normalized125 d q ε n = fun σ =>
        balancedCount118 (deal125 h) σ q ε / moment118 (deal125 h) q ε 1 := by
      funext σ
      rw [normalized125,dite_eq_left h]
    rw [he,ratio126,dite_eq_left h,pairLaw125]
    exact uniform_square126 (deal125 h) q ε _
  simp [sq125,normalized125,ratio126,h]

theorem normalized_nn126 (d q : ℕ) (ε : ℝ) (n : ℕ) (σ : space125 d n) :
    0 ≤ normalized125 d q ε n σ := by
  unfold normalized125
  split
  · unfold moment118 balancedCount118
    positivity
  exact le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_square126
#print axioms PaperB.Overlap107.exact_ratio126
#print axioms PaperB.Overlap107.normalized_nn126
