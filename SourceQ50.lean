module
public import PriceQ50

@[expose] public section

/-! Identify restricted table marginals with counts of source vertices and counts of target labels. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace SourceQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open TwinA50 PaletteQ50 LawL50

def inside (σ : V → C) (A : Finset C) : Finset V := univ.filter fun v => σ v ∈ A

omit [Fintype C] in
lemma mem {v : V} : v ∈ inside σ A ↔ σ v ∈ A := by simp [inside]

omit [Fintype C] in
lemma grouped (σ : V → C) (A : Finset C) (d : ℕ) (f : Slot V d → ℝ) :
    (∑ i ∈ A, ∑ e ∈ source σ d i, f e) =
      ∑ v ∈ inside σ A, ∑ j : Fin d, f (v,j) := by
  let S := inside σ A ×ˢ (univ:Finset (Fin d))
  have hs : ∀ e ∈ S, σ e.1 ∈ A := fun _ h => mem.mp (mem_product.mp h).1
  have he : ∀ i ∈ A, S.filter (fun e => σ e.1 = i) = source σ d i := by
    intro i hi
    ext e
    simp only [S,MatrixA50.source,mem_filter,mem_product,mem_univ,mem,true_and,and_true]
    exact and_iff_right_of_imp fun h : σ e.1 = i => h.symm ▸ hi
  rw [← sum_product]
  refine (sum_congr rfl fun i hi => ?_).trans (sum_fiberwise_of_maps_to hs f)
  rw [he i hi]

lemma marginal (σ : V → C) (r : Rows V C d) (A : Finset C) :
    ∑ i ∈ A, (freq (matrix σ r) i:ℝ) = (inside σ A).card * (d:ℝ) := by
  have he := grouped σ A d (fun _ => 1)
  simp only [freq,MatrixA50.marginal,load]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] using he

lemma row (σ : V → C) (r : Rows V C d) (i : C) (B : Finset C) :
    ∑ j ∈ B, (matrix σ r i j:ℝ) = ∑ e ∈ source σ d i, ind (r e.1 e.2 ∈ B) := by
  have hu : ∀ e ∈ source σ d i, r e.1 e.2 ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hu,← Fintype.sum_ite_mem B (fun j => (matrix σ r i j:ℝ))]
  refine sum_congr rfl fun j _ => ?_
  rw [MatrixA50.split]
  have he : ∀ e ∈ pool σ r i j, ind (r e.1 e.2 ∈ B) = ind (j ∈ B) :=
    fun _ h => by rw [(PoolA50.mem.mp h).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  by_cases hj : j ∈ B <;> simp [hj,ind,matrix]

end SourceQ50
#print axioms SourceQ50.marginal
#print axioms SourceQ50.row
