module
public import LegalA50

@[expose] public section

/-! A numerical bound for each symmetric table suffices to sum over all arrays. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace WeightedA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open ProfileA50 MatrixA50 PoolA50 CountA50 LegalA50 TailO50

def Price (C : Type*) [Fintype C] (m : ℕ) (Y : ℝ) :=
  ∀ D : Table C, Profile D m → ∃ z : C → C → ℝ,
    (∀ i, DrawO50.Law (z i)) ∧ (ways D:ℝ) ≤ Y * weight D z

def loss (n d q k : ℕ) (s p : ℝ) :=
  2^n * exp (-(rate d q k s * (p*n)))

variable {Y : ℝ} {D : Table C}
variable (hY : 0 ≤ Y) (hp : Price C m Y) (hq : 0 < Fintype.card C)
    (hs : 0 ≤ s) (hr : 0 ≤ rate d (Fintype.card C) k s)
include hY hp hq hs hr

lemma fixed (hd : Profile D m) (R : Finset (Rows V C d))
    (ht : ∀ r ∈ R, matrix σ r = D) (he : ∀ r ∈ R, RowsO50.bad k p r) :
    (∑ r ∈ R, (ways (matrix σ r):ℝ)) ≤
      Y*loss (Fintype.card V) d (Fintype.card C) k s p := by
  obtain ⟨z,hz,hy⟩ := hp D hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (RowsO50.bound
    (z:=fun v => z (σ v)) (fun _ => hz _) hq hs hr R he) hY)
  rw [mul_sum]
  refine sum_le_sum fun r h => ?_
  rw [MatrixA50.probability,ht r h]
  exact hy

lemma sum (h : ∀ G ∈ X, event σ k p G) (hm : Fintype.card V*d = 2*m) :
    (∑ r ∈ arrays X σ d, (ways (matrix σ r):ℝ)) ≤
      (↑((2*m+1)^((Fintype.card C)^2):ℕ):ℝ)*
        (Y*loss (Fintype.card V) d (Fintype.card C) k s p) := by
  have hv : ∀ r ∈ arrays X σ d, Profile (matrix σ r) m :=
    fun _ ht => valid (fun G hG => (h G hG).choose) hm ht
  have hm' : ∀ r ∈ arrays X σ d, matrix σ r ∈ options C m :=
    fun _ h => ProfileA50.mem (hv _ h)
  rw [← sum_fiberwise_of_maps_to hm',← ProfileA50.size,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun D _ => ?_
  let R := (arrays X σ d).filter fun r => matrix σ r = D
  by_cases hu : R.Nonempty
  · obtain ⟨r,hR⟩ := hu
    have hd : Profile D m := (mem_filter.mp hR).2 ▸ hv r (mem_filter.mp hR).1
    exact fixed hY hp hq hs hr hd R (fun _ h => (mem_filter.mp h).2)
      (fun _ hR => LegalA50.bad h (mem_filter.mp hR).1)
  unfold R at hu
  rw [not_nonempty_iff_eq_empty.mp hu,sum_empty]
  unfold loss
  positivity

end WeightedA50
#print axioms WeightedA50.sum
