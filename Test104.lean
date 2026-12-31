module
public import GrowStep100v103
public import FixedD50

@[expose] public section

/-! The initial fixed-scale estimate and the unweighted consequence
for the larger class of local geometries. The only geometric input
to the transfer is the bound on the maximum degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Independent44 Rare44 Redraw48 ObserveU50
open SparseS50 GridD50 DeviationD50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ K b : ℝ} {m N : ℕ} {x : V}

/-- The incidence estimate of TestG50.cost needs just the degree bound. -/
private theorem incidence104 (hd : ∀ y, ((G.nb y).card:ℝ) ≤ exp ℓ)
    (F : LState G L → ℝ) (x : V) (m : ℕ) :
    (∑ v, condVar (Fibre44.redraw (TestG50.lab G L x m v)) F) ≤
      exp ℓ * CostU50.cost x F := by
  let f y := condVar (experiment L {y} 0) F
  have hf : ∀ y, 0 ≤ f y := fun _ => CostU50.nn _ _
  calc
    _ ≤ ∑ v, ∑ y ∈ univ.erase x, if v ∈ G.nb y then f y else 0 := by
      refine sum_le_sum fun v _ =>
        (Product48.both L m F _ (Shape45.S_indep G v v x)).2.trans ?_
      rw [← sum_filter]
      refine le_trans (sum_le_sum (g:=f) fun y _ => CostU50.skip F y m) ?_
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
      intro y hy
      have hs : y ≠ x := by
        unfold Shape45.S at hy
        simp only [mem_filter] at hy
        exact hy.2.2.1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hs,mem_univ _⟩,
        (G.sym _ _).mp (Shape45.S_sub G v v x hy)⟩
    _ ≤ _ := by
      rw [sum_comm,CostU50.cost,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [Fintype.sum_ite_mem (G.nb y) (fun _ => f y),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hd y) (hf _)

theorem transfer104 (H : WideFrame99.Frame G L ℓ K) (x : V) (m : ℕ) (Y : V → LState G L → Prop)
    (J U : LState G L → Prop)
    (h : ∀ v s, (Fibre44.redraw (TestG50.lab G L x m v)).hit (Y v) s ≤ 1/ℓ^20)
    (hu : ∀ s, J s → ¬U s → tau V ℓ/2 ≤ ∑ v, ind (Y v s)) (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬U s) ≤
      tau V ℓ * (part F (fun s => ¬J s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F := by
  have hp := H.pos
  have ht : 0 ≤ tau V ℓ/2 := by unfold tau; positivity
  have h1 := TransferG50.test _ Y J U h ht hu F
  have h2 := incidence104 H.deg F x m
  have h3 : 4*((Fintype.card V:ℝ)*(1/ℓ^20)) ≤ tau V ℓ/ℓ := by
    unfold tau
    field_simp
    have h4 : 4 ≤ ℓ^3 := by
      linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 3 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  have h4 := mul_le_mul_of_nonneg_right h3 (normSq_nn F)
  rw [div_mul_eq_mul_div,mul_div_assoc] at h4
  linarith only [h1,h2,h4]


variable {p : ℝ} {k : ℕ}
theorem test104 (H : WideFrame99.Frame G L ℓ K) (d : InitialD50.fixed G L ℓ p m k x)
    (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬start k s) ≤
      tau V ℓ * (part F (fun _ => ¬True) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F := by
  refine transfer104 H x m (anomaly ℓ m x) (fun _ => True) _ (probability H.pos m x) ?_ F
  intro s _ he
  have ht := sum_le_sum (s:=univ) fun v _ => InitialD50.point d s v
  rw [sum_add_distrib] at ht
  have hu := d.exposure s (d.fraction s)
  have hp : tau V ℓ ≤ (Fintype.card V:ℝ)/500 := div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) (by norm_num)
    (by linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 16 ≠ 0)])
  unfold start mass at he
  unfold mass at hu
  linarith only [ht,hu,hp,le_of_not_ge he,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

theorem unmarked104 (H : WideFrame99.Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (d : InitialD50.fixed G L ℓ p m k x) : ApplyD50.ordinary G L k := by
  have hp := ChargeG50.unmarked H.min hn x _ _ (test104 H d)
  rw [show mass (fun _ : LState G L => ¬True) = 0 by simp [mass,ind],zero_add] at hp
  refine hp.trans ?_
  rw [div_le_iff₀ H.pos]
  linarith only [mul_le_mul_of_nonneg_right (show 1024 ≤ ℓ by linarith [H.min])
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.transfer104
#print axioms PaperB.Redraw93.test104
#print axioms PaperB.Redraw93.unmarked104
