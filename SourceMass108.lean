module
public import Source108

@[expose] public section

/-! Total mass of retained sources. A squared threshold is used even for
the linear deficit, so a single estimate pays both errors. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

private theorem diagonal_sum108 (T : Finset (Fin q)) (f : Cell q → ℝ) :
    (∑ a ∈ T.image (fun i => (i,i)), f a) = ∑ i ∈ T, f (i,i) :=
  sum_image (fun _ _ _ _ he => congrArg Prod.fst he)

theorem source_diagonal (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (f : Cell q → ℝ) :
    (∑ a ∈ sources108 x P, f a) = ∑ i ∈ sourceRows x P, f (i,i) :=
  diagonal_sum108 _ _

theorem source_loss (B : Balanced x) (H : Scale d q ℓ r) :
    (sourceTheta q)^2 * (q:ℝ) * (1 - ∑ a ∈ sources108 x P, cell x a) ≤
      defects x + (q:ℝ)^2 * hbar x P := by
  have hc := sum_le_sum (s:=J x) fun i hi => source_charge (P:=P) B H hi
  have hr : (∑ i ∈ J x, (if i ∈ sourceRows x P then (q:ℝ)*cell x (i,i) else 0)) =
      (q:ℝ) * ∑ a ∈ sources108 x P, cell x a := by
    have he : (J x).filter (fun i => i ∈ sourceRows x P) = sourceRows x P := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
    rw [←sum_filter,he,←mul_sum,source_diagonal]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hr,
    sum_add_distrib,←mul_sum] at hc
  have hh : (∑ i ∈ J x, cell x (i,i)*hsrc x P (i,i)) ≤ hbar x P := by
    rw [← diagonal_sum108 (J x) (fun a => cell x a*hsrc x P a)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
      mul_nonneg ((cell_law B).nn a) (hell_nonneg _ _)
  have he : ((J x)ᶜ.card:ℝ) + (J x).card = (q:ℝ) := by
    exact_mod_cast (card_compl_add_card (J x)).trans (Fintype.card_fin _)
  obtain ⟨ht,ht',_⟩ := H.source_bounds
  have hw := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) ((J x)ᶜ.card))
    (pow_le_one₀ ht.le ht' (n:=2))
  unfold defects
  linarith only [hc,hw,congrArg (fun t => (sourceTheta q)^2*t) he,
    mul_le_mul_of_nonneg_left hh (sq_nonneg (q:ℝ))]

theorem Profile.source_mass (D : Profile x P) (H : Scale d q ℓ r) (hx : MassBound x)
    (hh : hbar x P ≤ 100*(defects x + 1)/(q:ℝ)^2) :
    99/100 ≤ ∑ a ∈ sources108 x P, cell x a := by
  obtain ⟨ht,_,hcost⟩ := H.source_bounds
  have hp := H.qp
  have h₁ : 1 ≤ (q:ℝ)^(9/10:ℝ) :=
    Real.one_le_rpow (by linarith only [H.many]) (by norm_num)
  have h₂ := (le_div_iff₀ (by positivity)).mp hh
  have h₃ := source_loss (P:=P) D.bal H
  apply le_of_mul_le_mul_left _ (show 0 < (sourceTheta q)^2*(q:ℝ) by positivity)
  unfold MassBound at hx
  linarith only [h₁,h₂,h₃,hcost,hx]

theorem Profile.source_mass_of_rate (D : Profile x P) (H : Scale d q ℓ r)
    (hr : 99/100*ℓ ≤ r) (ha : Aligned x) (hx : MassBound x)
    (hs : 0 ≤ Draw84.rate d q) (hc : 2*Draw84.rate d q ≤ phi x P) :
    99/100 ≤ ∑ a ∈ sources108 x P, cell x a :=
  D.source_mass H hx (D.hbar108 H hr ha hs hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.source_loss
#print axioms PaperB.Overlap107.Profile.source_mass
#print axioms PaperB.Overlap107.Profile.source_mass_of_rate
