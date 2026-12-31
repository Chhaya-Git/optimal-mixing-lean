module
public import WeightedQ50

@[expose] public section

/-! Recover probabilities of the ordered graph tests and sum over all ambient colourings. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace CountQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open EnsembleY50 DenominatorN50 WitnessQ50 WeightedQ50 TailQ50

def factor (n d Q q k m : ℕ) (u p b ℓ s : ℝ) :=
  ((n:ℝ)*d+1)^(Q^2) * cost n d Q q k m u p b ℓ s * exp (8*n)

variable (H : Data (Fintype.card V) d ℓ) (ht : Fintype.card V*d = 2*m) (hm : 0 < m)
    (hu : 0 ≤ u) (hq : 1 < B.card) (hs : 0 ≤ s) (hr : 0 ≤ rate d B.card k s b)
include H ht hm hu hq hs hr

theorem single (σ : V → C) (p : ℝ) :
    uniform d (event B σ d k u p b ℓ)*volume (Fintype.card V) d m ≤
      factor (Fintype.card V) d (Fintype.card C) B.card k m u p b ℓ s := by
  let X := (ensemble V d).filter (event B σ d k u p b ℓ)
  have he : ∀ G ∈ X, event B σ d k u p b ℓ G := fun _ h => (mem_filter.mp h).2
  have hd : ∀ G ∈ X, ∀ v, (G.nb v).card = d :=
    fun _ h => EnsembleY50.mem.mp (mem_filter.mp h).1
  have hc := CountA50.count hd (fun G hG => (he G hG).1)
  have hy := WeightedQ50.sum H ht hm hu hq hs hr he
  have hh := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sum] at hh
  have hw := hh.trans hy
  rw [← ht,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hw
  exact ChargeA50.convert H ht _ hw

theorem bound (p : ℝ) :
    uniform d (fun G : Network V => ∃ σ, event B σ d k u p b ℓ G) *
        volume (Fintype.card V) d m ≤
      (Fintype.card C:ℝ)^Fintype.card V *
        factor (Fintype.card V) d (Fintype.card C) B.card k m u p b ℓ s := by
  have he : ∀ G : Network V, (∃ σ, event B σ d k u p b ℓ G) →
      ∃ σ ∈ (univ:Finset (V → C)), event B σ d k u p b ℓ G := by
    rintro G ⟨σ,h⟩
    exact ⟨σ,mem_univ _,h⟩
  refine le_trans (mul_le_mul_of_nonneg_right
    (UnionH50.union d univ (fun σ => event B σ d k u p b ℓ) he)
    (by unfold volume; positivity : 0 ≤ volume (Fintype.card V) d m)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun σ _ => single H ht hm hu hq hs hr σ p) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Nat.cast_pow]

end CountQ50
#print axioms CountQ50.bound
