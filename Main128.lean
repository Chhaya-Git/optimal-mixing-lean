module
public import Permutation128
public import First128
public import DirectLimit128

@[expose] public section

/-! Exact and limiting expected numbers of labelled vertex-disjoint cycle systems. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {A : Type} [Fintype A] {d n : ℕ}

def systems128 (ρ : Equiv.Perm A) (d n : ℕ) (σ : space125 d n) : ℕ :=
  if h : Even (n*d) then (univ.filter (realizes128 ρ (mate115 (deal125 h) σ))).card else 0

theorem average128 (ρ : Equiv.Perm A) (h : Even (n*d)) :
    (∑ σ, pairLaw125 d n σ * (systems128 ρ d n σ : ℝ)) =
      (n.descFactorial (Fintype.card A) : ℝ) * ((d:ℝ)*(d-1))^(Fintype.card A) *
        chance128 (Fintype.card A) (n*d/2) := by
  let P := fun (σ : space125 d n) (x : system128 A (Fin n) d) =>
    realizes128 ρ (mate115 (deal125 h) σ) x
  have hx (x : system128 A (Fin n) d) :
      (∑ σ, pairLaw125 d n σ * (if P σ x then (1:ℝ) else 0)) =
      if good128 x then chance128 (Fintype.card A) (n*d/2) else 0 := by
    by_cases hg : good128 x
    · simp only [pairLaw125,uniformWeight125,←mul_sum,sum_boole,ite_eq_left hg]
      rw [mul_comm,mul_one_div]
      exact perm_prob128 ρ h hg
    have hn (σ) : ¬ P σ x := fun hs => hg hs.1
    simp [hn,hg]
  have hd : ((d*(d-1):ℕ):ℝ) = (d:ℝ)*(d-1) := by cases d <;> simp
  have hs (σ : space125 d n) :
      (systems128 ρ d n σ : ℝ) = ∑ x, if P σ x then (1:ℝ) else 0 := by
    rw [systems128,dite_eq_left h,sum_boole]
  simp only [hs,mul_sum]
  rw [sum_comm]
  simp_rw [hx]
  rw [←sum_filter,sum_const,nsmul_eq_mul,count_good128,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,hd]

theorem disjoint128 (ρ : Equiv.Perm A) (hd : 0 < d) :
    Tendsto (fun n => ∑ σ, pairLaw125 d n σ * (systems128 ρ d n σ : ℝ))
      (evenSizes115 d) (nhds (((d:ℝ)-1)^(Fintype.card A))) := by
  refine (direct_limit128 d (Fintype.card A) hd).congr' ?_
  filter_upwards [even_eventually125 d] with n h
  rw [average128 ρ h,chance128,Nat.two_mul_div_two_of_even h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.average128
#print axioms PaperB.Overlap107.disjoint128
