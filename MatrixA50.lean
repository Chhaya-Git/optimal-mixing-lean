module
public import CountA50

@[expose] public section

/-! Group the slots first by source colour and then by target colour. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace MatrixA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open PoolA50 TwinA50

def source (σ : V → C) (d : ℕ) (i : C) :=
  univ.filter fun a : Slot V d => σ a.1 = i

def load (σ : V → C) (d : ℕ) (i : C) := (source σ d i).card

omit [Fintype C] in
lemma split (σ : V → C) (r : Rows V C d) (i j : C) :
    (source σ d i).filter (fun a => r a.1 a.2 = j) = pool σ r i j := by
  ext; simp [source,pool]

lemma total (σ : V → C) (d : ℕ) : ∑ i, load σ d i = Fintype.card V*d := by
  have hu : ∀ a ∈ (univ:Finset (Slot V d)), σ a.1 ∈ univ := fun _ _ => mem_univ _
  have he := sum_fiberwise_of_maps_to hu (fun _ => (1:ℕ))
  simpa [load,source,Slot] using he

lemma marginal (σ : V → C) (r : Rows V C d) (i : C) :
    ∑ j, matrix σ r i j = load σ d i := by
  have hu : ∀ a ∈ source σ d i, r a.1 a.2 ∈ univ := fun _ _ => mem_univ _
  have he := sum_fiberwise_of_maps_to hu (fun _ => (1:ℕ))
  simpa [load,matrix,split] using he

def weight (D : Table C) (z : C → C → ℝ) := ∏ i, ∏ j, z i j ^ D i j

lemma row (σ : V → C) (r : Rows V C d) (z : C → C → ℝ) (i : C) :
    (∏ a ∈ source σ d i, z (σ a.1) (r a.1 a.2)) = ∏ j, z i j ^ matrix σ r i j := by
  have hu : ∀ a ∈ source σ d i, r a.1 a.2 ∈ univ := fun _ _ => mem_univ _
  rw [← prod_fiberwise_of_maps_to hu]
  refine prod_congr rfl fun j _ => ?_
  rw [split]
  refine (prod_congr rfl (g:=fun _ => z i j) fun a ha => ?_).trans (by rw [prod_const,matrix])
  rw [(PoolA50.mem.mp ha).1,(PoolA50.mem.mp ha).2]

theorem probability (σ : V → C) (r : Rows V C d) (z : C → C → ℝ) :
    RowsO50.probability (fun v => z (σ v)) r = weight (matrix σ r) z := by
  have hu : ∀ a ∈ (univ:Finset (Slot V d)), σ a.1 ∈ univ := fun _ _ => mem_univ _
  have he := prod_fiberwise_of_maps_to hu (fun a => z (σ a.1) (r a.1 a.2))
  rw [Fintype.prod_prod_type] at he
  exact he.symm.trans (prod_congr rfl fun i _ => row σ r z i)

end MatrixA50
#print axioms MatrixA50.marginal
#print axioms MatrixA50.probability
