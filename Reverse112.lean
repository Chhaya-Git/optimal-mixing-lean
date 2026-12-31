module
public import RareTotal112
public import CleanWitness112

@[expose] public section

/-! Sum the losses over both axes. Each witness weight uses mass from
one fixed good row or column, so the sum of weights is at most 6/q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}
variable {b : Cell q} {ℓ r : ℝ}

theorem Scale.reverse112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, chance (d:=d+1) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).1 = i ∧ (z k).2 ≠ b.2)) ∧ (∃ k, z k = (i,b.2))) t ≤
      ((d:ℝ)+1)*t (i,b.2)*(q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J)
    (hc : ∀ j ∈ J.erase b.2, chance (d:=d+1) (fun z => cover111 I J z ∧
        (∀ k, ¬((z k).2 = j ∧ (z k).1 ≠ b.1)) ∧ (∃ k, z k = (b.1,j))) t ≤
      ((d:ℝ)+1)*t (b.1,j)*(q:ℝ)^(-(4/5):ℝ)*covChance111 t (d+2) I J) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b := by
  have h₁ := H.good_mass112 (hi _ hI)
  have h₂ := H.good_mass112 (hj _ hJ)
  have hm : 0 < blockMass111 t {b.1} {b.2} := by
    rw [(block_singleton111 _ _).1,bothMass111]
    have hp : 3/(q:ℝ) < 1/2 := (div_lt_iff₀ H.qp).mpr (by linarith only [H.many])
    linarith only [h₁,h₂,hp,ht.nn b]
  have he := H.clean_reverse112 ht hi hj hm
  rw [(block_singleton111 _ _).2,sdiff_singleton_eq_erase,sdiff_singleton_eq_erase] at he
  change (1-384*ℓ/q)*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b +
    chance (d:=d+1) (dirty112 I J {b.1} {b.2}) t at he
  have hs := (clean_split112 ht (d+1) I J b).trans
    (add_le_add (sum_le_sum hr) (sum_le_sum hc))
  have hR : ∑ i ∈ I.erase b.1, t (i,b.2) ≤ 3/(q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ht.nn _)).trans h₂
  have hC : ∑ j ∈ J.erase b.2, t (b.1,j) ≤ 3/(q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ht.nn _)).trans h₁
  simp only [←sum_mul,←mul_sum] at hs
  have hn := cov_nn111 ht (d+2) I J
  have hrare := H.rare_total112 (show d+1 ≤ d+2 by omega)
  rw [Nat.cast_succ] at hrare
  have hb : ((d:ℝ)+1)*(∑ i ∈ I.erase b.1, t (i,b.2)) +
      ((d:ℝ)+1)*(∑ j ∈ J.erase b.2, t (b.1,j)) ≤
      2*(((d:ℝ)+1)*3/q+1) := by
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ (d:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hC (show 0 ≤ (d:ℝ)+1 by positivity)]
  have hsum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (q:ℝ)^(-(4/5):ℝ) by positivity)) hn
  linarith only [he,hs,hsum,mul_le_mul_of_nonneg_right hrare hn]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.reverse112
