module
public import Far95
public import Joint95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

variable {Z : Finset V} {m : ℝ}

open Real

theorem grid_cost {d n ℓ k a : ℝ} (hd : 1 ≤ d) (hn : 0 < n) (hl : 1 ≤ ℓ)
    (hk : 0 ≤ k) (hk' : k ≤ ℓ) (ha : a ≤ n) (h : 10^6*ℓ^41 ≤ d) :
    k*(a*(d+1)^3/(n/ℓ^20)^2) ≤ d^5*ℓ^2/n := by
  have h₀ : 0 < ℓ := zero_lt_one.trans_le hl
  have hd₀ := zero_lt_one.trans_le hd
  have ht : d+1 ≤ 2*d := by linarith
  calc
    _ ≤ k*(n*(d+1)^3/(n/ℓ^20)^2) := by gcongr
    _ ≤ ℓ*(n*(2*d)^3/(n/ℓ^20)^2) := by gcongr
    _ = 8*ℓ^41*d^3/n := by field_simp; ring
    _ ≤ d*d^3/n := by
      have hx : 8*ℓ^41 ≤ d := by linarith only [h,pow_nonneg h₀.le 41]
      gcongr
    _ = d^4/n := by ring
    _ ≤ d^5/n := by gcongr; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) hn.le

/-- One exceptional set controls any fixed grid with at most log d levels.
The admissible starting point, mask, and tested centres can be arbitrary.
The thresholds must be fixed over the component. -/
theorem grid_family [Nonempty V] (hs : Admissible G blank A s) (S Z : Finset V)
    (m : ℝ) {d : ℕ} (hr : ∀ x, (G.nb x).card = d)
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ)) (H : Finset ℝ) (hh : (H.card:ℝ) ≤ log d) :
    ∃ E : Finset (Class G blank A s),
      (E.card:ℝ) ≤ (d:ℝ)^5*(log d)^2/Fintype.card V * Fintype.card (Class G blank A s) ∧
      ∀ w ∉ E, ∀ u ∈ H,
        |∑ x ∈ S, gridError G blank A Z m u x w.val| ≤ Fintype.card V/(log (d:ℝ))^20 := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let r := (Fintype.card V:ℝ)/(log (d:ℝ))^20
  have ht : 0 < r := by unfold r; positivity
  let bad := fun u => univ.filter (fun w : Class G blank A s =>
    r < |∑ x ∈ S, gridError G blank A Z m u x w.val|)
  refine ⟨H.biUnion bad,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_biUnion_le (s:=H) (t:=bad))).trans
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun i _ => grid_tail hs S Z m i hr ht) ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have he := MarginU50.power hl (by decide : 41 ≤ 100)
    rw [exp_log (zero_lt_one.trans hd')] at he
    exact mul_le_mul_of_nonneg_right (grid_cost hd'.le hn (by linarith only [hl])
      (Nat.cast_nonneg _) hh (Nat.cast_le.mpr (card_le_univ S)) he) (Nat.cast_nonneg _)
  · intro w hw u hu
    exact le_of_not_gt fun h =>
      hw (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.grid_cost
#print axioms PaperB.Redraw93.grid_family
