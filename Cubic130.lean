module
public import Power130
public import Single130
public import Main129

@[expose] public section

/-! All overlap classes are bounded in third moment under the ordinary pairing law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q k : ℕ} {ε : ℝ}

theorem bad_le130 {B : Type} [Fintype B] (j : B → ℕ) (d v n : ℕ)
    (σ : space125 d n) : bad129 j d v n σ ≤ all129 j d n σ := by
  by_cases hn : Even (n*d)
  · rw [bad129,all129,dite_eq_left hn,dite_eq_left hn]
    exact card_le_card fun _ ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩
  simp [bad129,all129,hn]

theorem cubic130 (hd : 0 < d) (r : Fin k → ℕ) (v : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in evenSizes115 d,
      ∑ σ, pairLaw125 d n σ * (bad129 (lengths129 r) d v n σ : ℝ)^3 ≤ C := by
  obtain ⟨m,c,hc,hc'⟩ := power130 r
  let T := (mult129 r)^3 * c
  have ht := (single130 (ordinary129 hd) k m).const_mul T
  let D := T * (1 + ∑ i : Fin k, (means125 d i.val)^m)
  refine ⟨D+1,?_⟩
  have hb := ht.eventually (gt_mem_nhds (show D < D+1 by linarith))
  filter_upwards [even_eventually125 d,hb] with n hn hu
  apply le_trans _ (le_of_lt hu)
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm T]
  refine mul_le_mul_of_nonneg_left ?_ ((uniform_law125 _).nn σ)
  let j := lengths129 r
  have hbad := bad_le130 j d v n σ
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hbad) 3) ?_
  have he := (div_eq_iff (mult_pos129 r).ne').mp (conversion129 hn σ r)
  change (all129 (lengths129 r) d n σ : ℝ)^3 ≤ _
  rw [he,mul_comm _ (mult129 r),mul_pow]
  dsimp only [T]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc' (counts127 d n σ ∘ Fin.val))
    (pow_nonneg (mult_pos129 r).le _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.bad_le130
#print axioms PaperB.Overlap107.cubic130
