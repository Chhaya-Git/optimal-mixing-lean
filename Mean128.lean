module
public import Main127

@[expose] public section

/-! Average the indicator of each directed tour and divide by the
number of initial ports per unoriented cycle. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000
variable {d n j : ℕ}

theorem mean128 (h : Even (n*d)) (a : ℝ)
    (ha : ∀ x : tour127 (Fin n) d j, good127 x →
      ((univ.filter fun σ : space125 d n => runs127 (mate115 (deal125 h) σ) x).card : ℝ) /
        Fintype.card (space125 d n) = a) :
    (∑ σ, pairLaw125 d n σ * (counts127 d n σ j : ℝ)) =
      (n.descFactorial (j+1) : ℝ) * ((d:ℝ)*(d-1))^(j+1) / (2*((j+1 : ℕ):ℝ)) * a := by
  let R := fun (x : tour127 (Fin n) d j) (σ : space125 d n) =>
    runs127 (mate115 (deal125 h) σ) x
  have hc (σ : space125 d n) :
      (counts127 d n σ j : ℝ) * (2*((j+1 : ℕ):ℝ)) =
      ∑ x, if R x σ then (1:ℝ) else 0 := by
    rw [counts127,dite_eq_left h,sum_boole]
    exact_mod_cast (total127 _ (mate_involutive115 (deal125 h) σ) j).symm
  have hx (x : tour127 (Fin n) d j) :
      (∑ σ, pairLaw125 d n σ * (if R x σ then (1:ℝ) else 0)) =
      if good127 x then a else 0 := by
    by_cases hg : good127 x
    · simp only [pairLaw125,uniformWeight125,←mul_sum,sum_boole,ite_eq_left hg]
      rw [mul_comm,mul_one_div]
      exact ha x hg
    have hn (σ) : ¬ R x σ := fun hs => hg hs.1
    simp [hn,hg]
  have hd : ((d*(d-1):ℕ):ℝ) = (d:ℝ)*(d-1) := by
    cases d <;> simp
  apply mul_right_cancel₀ (show (2*((j+1:ℕ):ℝ)) ≠ 0 by positivity)
  rw [sum_mul,mul_right_comm _ a,div_mul_cancel₀ _ (by positivity)]
  simp only [mul_assoc,hc,mul_sum]
  rw [sum_comm]
  simp_rw [hx]
  rw [←sum_filter,sum_const,nsmul_eq_mul,count_good127,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,hd,mul_assoc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mean128
