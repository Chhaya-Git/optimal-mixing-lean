module
public import BothSets111

@[expose] public section

/-! Separate the exponential factor for a missing pattern from the
probability of covering the surviving names. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {b : Cell q} {t : Cell q → ℝ}
variable {I J A B : Finset (Fin q)} {u ε : ℝ}

/-- Works for arbitrary missing sets, even when there is no surviving mass. -/
theorem pattern_upper111 (ht : Law t) (d : ℕ) (hA : A ⊆ I) (hB : B ⊆ J) :
    chance (d:=d) (pattern111 I J A B) t ≤
      exp ((d:ℝ)*(blockMass111 t A B-1)) := by
  let f := fun c : Cell q => if c.1 ∉ A ∧ c.2 ∉ B then t c else 0
  have h (z : Fin d → Cell q) : wordWeight (pattern111 I J A B) t z ≤ ∏ i, f (z i) := by
    unfold wordWeight
    split
    · next e =>
        have hc := ((pattern_target111 hA hB z).mp e).2
        exact le_of_eq (prod_congr rfl fun i _ => (ite_eq_left (hc i)).symm)
    exact prod_nonneg fun i _ => ite_nonneg (ht.nn _) le_rfl
  refine (sum_le_sum (s:=univ) fun z _ => h z).trans ?_
  rw [← Fintype.prod_sum (fun _ : Fin d => f),
    show ∑ c, f c = blockMass111 t A B from block_mass111 ht _ _,
    prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (block_mass_bounds111 ht _ _).1
    (by linarith only [Real.add_one_le_exp (blockMass111 t A B-1)]) d

def remCover111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :=
  chance (d:=d) (cover111 (I.erase b.1) (J.erase b.2)) (bothLaw111 t b)

theorem remCover_nn111 (ht : Law t) (d : ℕ) (I J : Finset (Fin q)) (b : Cell q) :
    0 ≤ remCover111 d I J t b := by
  have hn (c : Cell q) : 0 ≤ bothLaw111 t b c :=
    ite_nonneg (div_nonneg (ht.nn _) (both_mass_bounds111 ht _).1) le_rfl
  refine sum_nonneg fun z _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun i _ => hn _
  exact le_rfl

theorem pattern_good111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : GoodCell t ε b) (hε : ε ≤ 1) (hq : (12:ℝ) ≤ q) (d : ℕ)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    let E := exp (base111 (d+1) t b + u*slope111 (d+1) t b)
    let C := remCover111 d I J (mix111 t u) b
    let P := chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u)
    (1-72*((d:ℝ)+1)/(q:ℝ)^2)*E*C ≤ P ∧ P ≤ (1+12/(q:ℝ))*E*C := by
  have h := both_power_good111 ht hu hb hε hq d
  have hn := remCover_nn111 (mix_law111 ht hu) d I J b
  dsimp only
  rw [pattern_cond_all111 (mix_law111 ht hu) d hI hJ]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hn,mul_le_mul_of_nonneg_right h.2 hn⟩

theorem pattern_transfer111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : GoodCell t ε b) (hε : ε ≤ 1) (hq : (12:ℝ) ≤ q) (d : ℕ)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) {C δ : ℝ} (hc : 0 ≤ C)
    (hδ : 36/(q:ℝ) ≤ δ) (hδ' : δ ≤ 1)
    (hc' : remCover111 d I J (mix111 t u) b ≤ (1+δ/3)*C) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
    (1+δ)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*C := by
  have h := (pattern_good111 ht hu hb hε hq d hI hJ).2
  have hn : 0 ≤ δ := le_trans (by positivity) hδ
  refine h.trans ?_
  have h₁ : 1 + 12/(q:ℝ) ≤ 1+δ/3 := by
    linarith only [hδ,show 36/(q:ℝ) = 3*(12/q) by ring]
  have h₂ : (1+δ/3)^2 ≤ 1+δ := by
    linarith only [hn,mul_le_mul_of_nonneg_left hδ' hn]
  let E := exp (base111 (d+1) t b + u*slope111 (d+1) t b)
  have he : 0 ≤ E := (exp_pos _).le
  calc
    _ ≤ (1+δ/3)*E*((1+δ/3)*C) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ he) hc'
        (remCover_nn111 (mix_law111 ht hu) _ _ _ _) (by positivity)
    _ = (1+δ/3)^2*E*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ he) hc

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pattern_upper111
#print axioms PaperB.Overlap107.remCover_nn111
#print axioms PaperB.Overlap107.pattern_good111
#print axioms PaperB.Overlap107.pattern_transfer111
