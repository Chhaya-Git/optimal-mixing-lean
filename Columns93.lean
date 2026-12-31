module
public import Redraw93
public import Fractional93
public import Cut93
public import ColumnsC50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real CutsC50

variable {V C : Type*} [Fintype V] [DecidableEq C] {G : Network V}
  {c : V → C} {F : Finset V} {ℓ : ℝ}

/-- The number of centres with too large a load is at most the column
mass. The positive-part argument works for fractional weights without
choosing or rounding a set of heaviest sites. -/
theorem high_load [Nonempty V] (h : UpperX50.Upper G ℓ 1024) (hl : 0 < ℓ)
    (p : V → ℝ) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (hm : ∑ y, p y ≤ 5*Fintype.card V*ℓ/exp ℓ) :
    ((univ.filter (fun x => 2055*ℓ < ∑ y ∈ G.nb x, p y)).card:ℝ) ≤ ∑ y, p y := by
  let S : Finset V := univ.filter (fun x => 2055*ℓ < ∑ y ∈ G.nb x, p y)
  change (S.card:ℝ) ≤ _
  by_cases hs : S.Nonempty
  · have ht := fractional (count G S) p hp (cut93 h S)
    rw [ColumnsC50.identity] at ht
    have ha : ∑ _ ∈ S, 2055*ℓ < ∑ x ∈ S, ∑ y ∈ G.nb x, p y :=
      sum_lt_sum_of_nonempty hs fun _ hx => (mem_filter.mp hx).2
    rw [sum_const,nsmul_eq_mul,mul_comm] at ha
    exact sparse93 (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr (card_pos.mpr hs)) hl hm (ha.trans_le ht)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
    exact sum_nonneg fun y _ => (hp y).1

variable [Fintype C]

def Lists.over (D : Lists c F) (G : Network V) (ℓ : ℝ) (x : V) :=
  univ.filter fun i => 2055*ℓ < D.load G x i

/-- Equation (loads) in the redraw proof, with K₁=2055 and C₄=1. -/
theorem Lists.over_count [Nonempty V] (D : Lists c F)
    (h : UpperX50.Upper G ℓ 1024) (hl : 0 < ℓ)
    (hm : ∀ i, ∑ y, D.weight y i ≤ 5*Fintype.card V*ℓ/exp ℓ) :
    (∑ x, ((D.over G ℓ x).card:ℝ)) ≤ F.card := by
  have hcol (i : C) :
      (∑ x : V, if 2055*ℓ < D.load G x i then (1:ℝ) else 0) ≤ ∑ y, D.weight y i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact high_load h hl (fun y => D.weight y i)
      (fun y => ⟨D.weight_nonneg y i, (D.weight_le y i).trans (by norm_num)⟩) (hm i)
  have ha := sum_le_sum (s:=univ) fun i _ => hcol i
  rw [sum_comm, sum_comm (f:=fun i y => D.weight y i)] at ha
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,D.total] at ha
  simpa [Lists.over] using ha

end PaperB.Redraw93
#print axioms PaperB.Redraw93.high_load
#print axioms PaperB.Redraw93.Lists.over_count
