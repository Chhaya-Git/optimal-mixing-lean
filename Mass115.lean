module
public import MassMaximum115

@[expose] public section

/-! A lower bound on the size of an empirical class. The factor is
polynomial in the number of labelled positions for a fixed alphabet. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty I]

theorem type_mass_lower115 (f : I → A) :
    1 ≤ (Fintype.card I + 1:ℝ)^Fintype.card A * typeMass115 (emp115 f) f := by
  let W (g : I → A) := ∏ i, emp115 f (g i)
  let R := (univ : Finset (I → A)).image table115
  have ht : ∀ g : I → A, g ∈ univ → table115 g ∈ R :=
    fun g hg => mem_image_of_mem table115 hg
  have hw := empirical_law115 f
  have hsum : ∑ g, W g = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun _ : I => emp115 f)]
    simp [hw.total]
  obtain ⟨g,_,hm⟩ := exists_max_image univ (fun g : I → A => typeMass115 (emp115 f) g)
    ⟨f,mem_univ f⟩
  have hm' : ∀ h : I → A, typeMass115 (emp115 f) h ≤ typeMass115 (emp115 f) g :=
    fun h => hm h (mem_univ h)
  have hle : 1 ≤ (R.card:ℝ)*typeMass115 (emp115 f) g := by
    rw [←hsum,←sum_fiberwise_of_maps_to ht W,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨h,_,rfl⟩ := mem_image.mp hs
    exact hm' h
  have hp : 0 < typeMass115 (emp115 f) g := by
    by_contra! h
    linarith only [hle,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) R.card) h]
  have he : typeMass115 (emp115 f) g = typeMass115 (emp115 f) f := by
    unfold typeMass115
    rw [type_mode115 f hp hm']
  rw [←he]
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact_mod_cast number_tables115 (univ : Finset (I → A))

theorem type_mass115 (f : I → A) :
    typeMass115 (emp115 f) f =
      ((univ.filter fun g : I → A => table115 g = table115 f).card:ℝ) *
        exp (-(Fintype.card I:ℝ)*entropy (emp115 f)) := by
  have he (g : I → A) (hg : g ∈ univ.filter fun g : I → A => table115 g = table115 f) :
      (∏ i, emp115 f (g i)) = exp (-(Fintype.card I:ℝ)*entropy (emp115 f)) := by
    rw [←same_table115 (mem_filter.mp hg).2]
    exact empirical_weight115 g
  rw [typeMass115,sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem type_lower115 (f : I → A) :
    exp ((Fintype.card I:ℝ)*entropy (emp115 f)) ≤
      ((Fintype.card I + 1:ℝ)^Fintype.card A) *
        ((univ.filter fun g : I → A => table115 g = table115 f).card:ℝ) := by
  have h := type_mass_lower115 f
  rw [type_mass115,←mul_assoc,neg_mul,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),
    one_mul] at h
  exact h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.type_mass_lower115
#print axioms PaperB.Overlap107.type_mass115
#print axioms PaperB.Overlap107.type_lower115
