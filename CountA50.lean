module
public import EncodeA50

@[expose] public section

/-! Count the ordered networks in one fibre of the target-colour array. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace CountA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open OrdersA50 PoolA50 EncodeA50

def ways (D : Table C) := ∏ e ∈ GraphY50.all C, (D e.1 e.2).factorial

lemma cardinal (o : Fiber X σ r) : Fintype.card (Code σ r) = ways (matrix σ r) := by
  unfold Code
  rw [Fintype.card_pi,ways,← Finset.prod_coe_sort (GraphY50.all C) (fun e => (matrix σ r e.1 e.2).factorial)]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.card_equiv (matchPools o e.1.1 e.1.2),Fintype.card_coe]
  rfl

theorem bound (h : ∀ G ∈ X, G.proper σ) (r : Rows V C d) :
    Fintype.card (Fiber X σ r) ≤ ways (matrix σ r) := by
  by_cases hn : Nonempty (Fiber X σ r)
  · obtain ⟨o⟩ := hn
    exact (Fintype.card_le_of_injective data (EncodeA50.injective h)).trans_eq (cardinal o)
  rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hn)]
  exact Nat.zero_le _

def arrays (X : Finset (Network V)) (σ : V → C) (d : ℕ) :=
  univ.image (labels σ (X:=X) (d:=d))

omit [Fintype C] in
lemma occurs : r ∈ arrays X σ d ↔ Nonempty (Fiber X σ r) := by
  simp [arrays,Fiber]

theorem count (hd : ∀ G ∈ X, ∀ v, (G.nb v).card = d) (h : ∀ G ∈ X, G.proper σ) :
    X.card*d.factorial^Fintype.card V ≤
      ∑ r ∈ arrays X σ d, ways (matrix σ r) := by
  have ht : ∀ o ∈ (univ:Finset (Ordered X d)), labels σ o ∈ arrays X σ d :=
    fun _ hu => mem_image_of_mem _ hu
  have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,OrdersA50.count hd] at he
  refine le_trans he.symm.le (sum_le_sum fun r _ => ?_)
  rw [← Fintype.card_subtype]
  exact bound h r

end CountA50
#print axioms CountA50.bound
#print axioms CountA50.count
