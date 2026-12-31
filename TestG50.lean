module
public import TransferG50

@[expose] public section

/-! A single empirical estimate, with the cost of the whole
neighbourhood charged just once per incidence. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace TestG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open TransferG50

def lab (G : Network V) (L : V → Finset C) (x : V) (m : ℕ) (v : V) :=
  Independent44.lab (G:=G) L (Shape45.S G v v x) m

lemma cost (H : Frame G L ℓ K) (F : LState G L → ℝ) (x : V) (m : ℕ) :
    (∑ v, condVar (Fibre44.redraw (lab G L x m v)) F) ≤ exp ℓ * CostU50.cost x F := by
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
      exact mul_le_mul_of_nonneg_right (H.deg y) (hf _)

theorem test (H : Frame G L ℓ K) (x : V) (m : ℕ) (Y : V → LState G L → Prop)
    (J U : LState G L → Prop)
    (h : ∀ v s, (Fibre44.redraw (lab G L x m v)).hit (Y v) s ≤ 1/ℓ^20)
    (hu : ∀ s, J s → ¬U s → tau V ℓ/2 ≤ ∑ v, ind (Y v s)) (F : LState G L → ℝ) :
    tau V ℓ * part F (fun s => ¬U s) ≤
      tau V ℓ * (part F (fun s => ¬J s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F := by
  have hp := H.pos
  have ht : 0 ≤ tau V ℓ/2 := by unfold tau; positivity
  have h1 := TransferG50.test _ Y J U h ht hu F
  have h2 := cost H F x m
  have h3 : 4*((Fintype.card V:ℝ)*(1/ℓ^20)) ≤ tau V ℓ/ℓ := by
    unfold tau
    field_simp
    have h4 : 4 ≤ ℓ^3 := by
      linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 3 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  have h4 := mul_le_mul_of_nonneg_right h3 (normSq_nn F)
  rw [div_mul_eq_mul_div,mul_div_assoc] at h4
  linarith only [h1,h2,h4]

end TestG50
#print axioms TestG50.cost
#print axioms TestG50.test
