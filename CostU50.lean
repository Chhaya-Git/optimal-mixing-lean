module
public import ReachU50

@[expose] public section

/-! Product variance and incidence for eligible centres, including
a possible skip determined by an exterior list. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open Moves49 Roots50
namespace CostU50
set_option maxHeartbeats 2000000
variable {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] {G : Network V}
    {L : V → Finset C} {x : V} {i : ↥(L x)} {ℓ K R u : ℝ}

lemma nn (X : Experiment Ω) (F : Ω → ℝ) : 0 ≤ condVar X F :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (X.nonneg s t) (sq_nonneg _)

lemma skip (F : LState G L → ℝ) (y : V) (m : ℕ) :
    condVar (experiment L {y} m) F ≤ condVar (experiment L {y} 0) F := by
  let X := experiment (G:=G) L {y} m
  let Z := experiment (G:=G) L {y} 0
  refine sum_le_sum fun s _ => ?_
  by_cases hs : Independent44.skip L m s y
  · refine (Derivative49.var X F s).trans (le_trans (b:=0) ?_ (sum_nonneg fun t _ =>
      mul_nonneg (Z.nonneg s t) (sq_nonneg _)))
    refine le_of_eq (sum_eq_zero fun t _ => ?_)
    rcases (X.nonneg s t).eq_or_lt with h|h
    · rw [← h,zero_mul]
    have he := Root44.support L m (Telescope49.single G y) h
    have ht : atSite y s t := fun v hv => he.1 v (by simpa using hv)
    have h1 := he.2 y (mem_singleton_self _)
    rw [eff,ite_eq_left hs,mem_singleton] at h1
    have e := same_colour ht (show atSite y s s from fun _ _ => rfl) h1
    rw [e,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have he : (experiment L {y} m).P s = (experiment L {y} 0).P s := by
    funext t
    rw [Split45.P_form L m (Telescope49.single G y),Split45.P_form L 0 (Telescope49.single G y)]
    simp only [prod_singleton,mem_singleton,forall_eq,eff,
      Independent44.skip,Nat.not_lt_zero,ite_false]
    simp only [Independent44.skip] at hs
    simp [hs]
  rw [he]

def cost (x : V) (F : LState G L → ℝ) :=
  ∑ y ∈ univ.erase x, condVar (experiment L {y} 0) F

lemma nonneg (x : V) (F : LState G L → ℝ) : 0 ≤ cost x F := sum_nonneg fun _ _ => nn _ _

lemma constant (G : Network V) (L : V → Finset C) (x : V) :
    cost x (fun _ : LState G L => 1) = 0 := by
  have h0 (X : Experiment (LState G L)) : condVar X (fun _ => 1) = 0 := by
    simp [condVar,Flags.tot,X.stochastic]
  simp [cost,h0]

lemma field (hu : 1 ≤ u) (F : Env G L x i → ℝ) :
    cost x F ≤ 2*u*Incidence50.cost u F := by
  rw [Incidence50.cost,mul_sum]
  exact sum_le_sum fun y _ => Star50.variance hu F y

lemma first (F : LState G L → ℝ) (x : V) :
    (∑ v : Root G L x, condVar (Fibre44.redraw (centre v)) F) ≤ cost x F := by
  let f y := condVar (experiment L {y} 0) F
  change ∑ v : Root G L x, f v.1 ≤ _
  rw [← sum_image (show Set.InjOn (fun v : Root G L x => v.1) ↑(univ : Finset (Root G L x))
    from Subtype.val_injective.injOn)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => nn _ _)
  intro y hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact mem_erase.mpr ⟨v.2.1,mem_univ _⟩

lemma zero (F : LState G L → ℝ) (x : V) :
    (∑ v : Root G L x, condVar (Fibre44.redraw (stay v)) F) = 0 := by
  refine sum_eq_zero fun v _ => ?_
  change condVar (experiment L ∅ 0) F = 0
  rw [Product48.var_eq,Projection48.loss,Product48.empty,sub_self]

theorem neighbours (H : Frame G L ℓ K) (F : LState G L → ℝ) (x : V) (R : ℝ) :
    (∑ v : Root G L x, condVar (Fibre44.redraw (N R ℓ v)) F) ≤ exp ℓ * cost x F := by
  let f y := condVar (experiment L {y} 0) F
  have hf : ∀ y, 0 ≤ f y := fun _ => nn _ _
  calc
    _ ≤ ∑ v : Root G L x, ∑ y ∈ G.nb v.1, f y := by
      refine sum_le_sum fun v _ =>
        (Product48.both L (cutoff R ℓ) F _ v.2.2.2.2.1).2.trans ?_
      exact sum_le_sum fun y _ => skip F y _
    _ ≤ ∑ v, ∑ y ∈ univ.erase x, if v ∈ G.nb y then f y else 0 := by
      refine le_trans ?_ (ReachU50.sub G L x _ (fun v => sum_nonneg fun y _ => ?_))
      · refine sum_le_sum fun v _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
        intro y hy
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => v.2.2.1 (e ▸ hy),mem_univ _⟩,
          (G.sym _ _).mp hy⟩
      split_ifs
      · exact hf _
      exact le_rfl
    _ ≤ _ := by
      rw [sum_comm,cost,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [Fintype.sum_ite_mem (G.nb y) (fun _ => f y),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (H.deg y) (hf _)

end CostU50
#print axioms CostU50.skip
#print axioms CostU50.neighbours
