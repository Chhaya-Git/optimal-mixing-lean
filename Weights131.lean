module
public import Outside131

@[expose] public section

/-! The empirical distribution under the planted measure. The mass outside
any fixed neighbourhood vanishes even after a polynomial rescaling. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

variable {n d q : ℕ}

def weight131 (h : Even (n*d)) (ε : ℝ) (f : Fin n → marked118 (Fin q) d) :=
  choices130 (deal125 h) Prod.swap (ports115 f) /
    ((Fintype.card (space125 d n):ℝ) * moment118 (deal125 h) q ε 1)

theorem weight_nn131 (h : Even (n*d)) (ε : ℝ) (f : Fin n → marked118 (Fin q) d) :
    0 ≤ weight131 h ε f := by
  unfold weight131 choices130 moment118 balancedCount118
  positivity

theorem weight_eq131 (h : Even (n*d)) (ε : ℝ) (f : Fin n → marked118 (Fin q) d) :
    weight131 h ε f = shuffle115 (ports115 f) (opp115 (deal125 h) Prod.swap) /
      moment118 (deal125 h) q ε 1 := by
  rw [weight131,←div_div,choices130,shuffle115]
  congr 2
  exact congrArg (fun i : Fintype (space125 d n) => (i.card:ℝ)) (Subsingleton.elim _ _)

theorem weight_sum131 (h : Even (n*d)) (q : ℕ) (ε : ℝ)
    (hm : 0 < moment118 (deal125 h) q ε 1) :
    (∑ f ∈ singleSet115 (Fin n) d q (balancedOne118 d q ε), weight131 h ε f) = 1 := by
  simp only [weight_eq131,←sum_div]
  rw [←pairMean_eq115,first_moment118]
  simp only [moment118,pow_one]
  exact div_self (by simpa only [moment118,pow_one] using hm.ne')

theorem away131 (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {U : Set (OneData114 d q)} (hu : IsOpen U) (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    (k : ℕ) (η a : ℝ) (hη : 0 < η) (ha : 0 < a) :
    ∀ᶠ n in evenSizes115 d, ∀ (h : Even (n*d)) (ε : ℝ),
      a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * moment118 (deal125 h) q ε 1 →
      (n:ℝ)^k * (∑ f ∈ singleSet115 (Fin n) d q Uᶜ, weight131 h ε f) < η := by
  obtain ⟨n₀,hout⟩ := outside131 hq hd hu hc k (η*a) (mul_pos hη ha)
  filter_upwards [(eventually_ge_atTop (max n₀ 1)).filter_mono (evenSizes115.le d)] with n hn
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have : Nonempty (Fin n) := ⟨⟨0,hn₁⟩⟩
  intro h ε hm
  have hx := hout (Fin n) _ (deal125 h) (by simpa using hn₀)
  rw [Fintype.card_fin] at hx
  have hp := pos_of_mul_pos_right (ha.trans_le hm) (exp_pos _).le
  simp only [weight_eq131,←sum_div,←mul_div_assoc]
  rw [div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ (exp_pos (-((n:ℝ)*Draw84.rate d q))).le
  exact (show _ = _ from mul_left_comm _ _ _).trans_lt
    ((by rw [←mul_assoc]; exact hx : _ < η*a).trans_le
      ((mul_le_mul_of_nonneg_left hm hη.le).trans_eq (by ring)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weight_nn131
#print axioms PaperB.Overlap107.weight_eq131
#print axioms PaperB.Overlap107.weight_sum131
#print axioms PaperB.Overlap107.away131
