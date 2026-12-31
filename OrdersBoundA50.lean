module
public import ChargeA50

@[expose] public section

/-! After summing over colourings only the numerical table estimate remains. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace OrdersBoundA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open ScopeH50 EnsembleY50 DenominatorN50 LegalA50 WeightedA50 TailO50

def factor (n d q k : ℕ) (p s Y : ℝ) :=
  ((n:ℝ)*d+1)^(q^2) * (Y*loss n d q k s p)*exp (8*n)

variable {Y : ℝ} (H : Data (Fintype.card V) d ℓ) (hm : Fintype.card V*d = 2*m)
    (hY : 0 ≤ Y) (hp : Price C m Y) (hq : 0 < Fintype.card C)
    (hs : 0 ≤ s) (hr : 0 ≤ rate d (Fintype.card C) k s)
include H hm hY hp hq hs hr

theorem single (σ : V → C) (p : ℝ) :
    uniform d (event σ k p)*volume (Fintype.card V) d m ≤
      factor (Fintype.card V) d (Fintype.card C) k p s Y := by
  let X := (ensemble V d).filter (event σ k p)
  have he : ∀ G ∈ X, event σ k p G := fun _ h => (mem_filter.mp h).2
  have hd : ∀ G ∈ X, ∀ v, (G.nb v).card = d :=
    fun _ h => EnsembleY50.mem.mp (mem_filter.mp h).1
  have ht := CountA50.count hd (fun G hG => (he G hG).choose)
  have hu := WeightedA50.sum hY hp hq hs hr he hm
  have hh := (Nat.cast_le (α:=ℝ)).mpr ht
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sum] at hh
  have hw := hh.trans hu
  rw [← hm,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hw
  exact ChargeA50.convert H hm _ hw

theorem bound (p : ℝ) :
    uniform d (fun G : Network V => ¬BoundsE50.Poor G C p k)*volume (Fintype.card V) d m ≤
      (Fintype.card C:ℝ)^Fintype.card V * factor (Fintype.card V) d (Fintype.card C) k p s Y := by
  have he : ∀ G : Network V, ¬BoundsE50.Poor G C p k →
      ∃ σ ∈ (univ:Finset (V → C)), event σ k p G := by
    intro G hG
    obtain ⟨σ,h⟩ := LegalA50.witness hG
    exact ⟨σ,mem_univ _,h⟩
  refine le_trans (mul_le_mul_of_nonneg_right
    (UnionH50.union d univ (fun σ => event σ k p) he)
    (by unfold volume; positivity : 0 ≤ volume (Fintype.card V) d m)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun σ _ => single H hm hY hp hq hs hr σ p) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Nat.cast_pow]

end OrdersBoundA50
#print axioms OrdersBoundA50.bound
