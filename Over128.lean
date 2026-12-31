module
public import Force128
public import DirectLimit128

@[expose] public section

/-! An indexed family of O(n^k) prescriptions with k+1 disjoint
pairs has vanishing expected contribution. The indices may encode
the same prescription more than once. -/
noncomputable section
open scoped Classical Topology
namespace PaperB.Overlap107
open Filter Finset
set_option maxHeartbeats 500000
variable {d k : ℕ} {B : ℕ → Type} [∀ n, Fintype (B n)]

def overCount128 (t : ∀ n, B n → (Fin (k+1) × Bool ↪ Fin n × Fin d))
    (n : ℕ) (σ : space125 d n) : ℕ :=
  if h : Even (n*d) then
    (univ.filter fun b : B n => ∀ i,
      mate115 (deal125 h) σ (t n b (i,true)) = t n b (i,false)).card
  else 0

theorem over_mean128 (t : ∀ n, B n → (Fin (k+1) × Bool ↪ Fin n × Fin d))
    {n : ℕ} (h : Even (n*d)) :
    (∑ σ, pairLaw125 d n σ * (overCount128 t n σ : ℝ)) =
      (Fintype.card (B n):ℝ) * chance128 (k+1) (n*d/2) := by
  let P := fun (σ : space125 d n) (b : B n) =>
    ∀ i, mate115 (deal125 h) σ (t n b (i,true)) = t n b (i,false)
  have he (b : B n) : (∑ σ : space125 d n, pairLaw125 d n σ *
      (if P σ b then (1:ℝ) else 0)) = chance128 (k+1) (n*d/2) := by
    simp only [pairLaw125,uniformWeight125,←mul_sum]
    rw [sum_boole,mul_comm,mul_one_div]
    rw [←force128 (deal125 h) (t n b)]
    refine congrArg₂ (fun a b : ℕ => (a:ℝ) / (b:ℝ)) (congrArg Finset.card ?_) ?_
    · ext σ
      simp [P]
    exact congrArg (fun t : Fintype (space125 d n) => @Fintype.card _ t)
      (Subsingleton.elim _ _)
  have hs (σ : space125 d n) :
      (overCount128 t n σ : ℝ) = ∑ b, if P σ b then (1:ℝ) else 0 := by
    rw [overCount128,dite_eq_left h,sum_boole]
  simp only [hs,mul_sum]
  rw [sum_comm]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem over128 (hd : 0 < d) {C : ℝ}
    (hB : ∀ᶠ n : ℕ in evenSizes115 d, (Fintype.card (B n):ℝ) ≤ C * (n:ℝ)^k)
    (t : ∀ n, B n → (Fin (k+1) × Bool ↪ Fin n × Fin d)) :
    Tendsto (fun n : ℕ => ∑ σ, pairLaw125 d n σ * (overCount128 t n σ : ℝ))
      (evenSizes115 d) (𝓝 0) := by
  have hl := (loss_limit128 d k hd).const_mul C
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · refine Eventually.of_forall fun n => sum_nonneg fun σ _ => ?_
    unfold pairLaw125 uniformWeight125
    positivity
  filter_upwards [even_eventually125 d,hB] with n h hn
  rw [over_mean128 t h,chance128,Nat.two_mul_div_two_of_even h,←mul_assoc C]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.over_mean128
#print axioms PaperB.Overlap107.over128
