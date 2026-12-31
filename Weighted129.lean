module
public import Excess128

@[expose] public section

/-! A uniform upper bound on the probability of each fixed finite matching
transfers the ordinary excess estimate to a nonnegative weighted law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Filter Finset
set_option maxHeartbeats 1500000

def sparse129 (d : ℕ) (P : ∀ n, space125 d n → ℝ) :=
  ∀ v, ∃ C : ℝ, ∀ᶠ n in evenSizes115 d, ∀ (h : Even (n*d))
    (t : Fin (v+1) × Bool ↪ Fin n × Fin d),
      (∑ σ : space125 d n, P n σ *
        (if ∀ i, mate115 (deal125 h) σ (t (i,true)) = t (i,false) then (1:ℝ) else 0)) ≤
        C * chance128 (v+1) (n*d/2)

variable {A : Type} [Fintype A] {d v : ℕ}

theorem weighted129 (P : ∀ n, space125 d n → ℝ) (hP : ∀ n σ, 0 ≤ P n σ)
    (hb : sparse129 d P) (hd : 0 < d)
    (s : ∀ n, Finset (system128 A (Fin n) d))
    (hs : ∀ n, ∀ x ∈ s n, (sites128 x).card = v)
    (t : ∀ n, ↥(s n) → (Fin (v+1) × Bool ↪ Fin n × Fin d)) :
    Tendsto (fun n : ℕ => ∑ σ, P n σ * (overCount128 t n σ : ℝ))
      (evenSizes115 d) (nhds 0) := by
  obtain ⟨C,hC⟩ := hb v
  have hl := (excess128 hd s hs t).const_mul C
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact Eventually.of_forall fun n =>
      sum_nonneg fun σ _ => mul_nonneg (hP n σ) (Nat.cast_nonneg _)
  filter_upwards [even_eventually125 d,hC] with n h hbound
  let E (σ : space125 d n) (b : ↥(s n)) :=
    ∀ i, mate115 (deal125 h) σ (t n b (i,true)) = t n b (i,false)
  have he (σ : space125 d n) :
      (overCount128 t n σ : ℝ) = ∑ b, if E σ b then (1:ℝ) else 0 := by
    rw [overCount128,dite_eq_left h,sum_boole]
  rw [over_mean128 t h,mul_left_comm C,←nsmul_eq_mul,←card_univ,←sum_const]
  simp only [he,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun b _ => hbound h (t n b)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weighted129
