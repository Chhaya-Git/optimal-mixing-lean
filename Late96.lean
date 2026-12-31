module
public import Frame96
public import Convert96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

theorem load_inv (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (m : ℝ) (x : V) (s : V → C) :
    loadCost G blank A Z m x s ≤ ∑ y ∈ G.nb x, invSize G blank A s y := by
  unfold loadCost
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (chosen_sub (G:=G) (blank:=blank) (A:=A) (Z:=Z) (m:=m) (x:=x) (s:=s))
    (fun y _ _ => invSize_nonneg G blank A s y))
  exact sum_congr rfl fun y hy => by
    rw [invSize,ite_eq_left (flex_inside G blank A s y (mem_inter.mp hy).2)]

theorem load_uniform (h : Frame96 G A Z d ℓ B) (hm : 2 ≤ m) (hH : ℓ ≤ H*m) :
    loadCost G blank A Z m x s ≤ H*d/ℓ := by
  have hm' : 0 < m := by linarith
  have hℓ := h.lpos
  have hd := h.dpos
  let J := chosen G blank A Z m x s
  calc
    _ ≤ ∑ _ ∈ J, (1:ℝ)/m := by
      apply sum_le_sum
      intro y hy
      exact one_div_le_one_div_of_le hm' (mem_filter.mp (mem_inter.mp hy).1).2.2.2
    _ = J.card / m := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ d/m := div_le_div_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card chosen_sub)).trans (h.regular x)) hm'.le
    _ ≤ H*d/ℓ := by
      rw [div_le_div_iff₀ hm' hℓ]
      linarith only [mul_le_mul_of_nonneg_left hH hd.le]

variable [Nonempty V]

/-- Second redraw. The cutoff itself bounds all reciprocal costs.
The only exceptional centres are on triangles or see too many
neighbours below the first cutoff. -/
theorem Frame96.late (h : Frame96 G A Z d ℓ B) (hm : 2 ≤ m)
    (hH : 0 ≤ H) (hmH : ℓ ≤ H*m) (hu : 2*u ≤ ℓ*exp (-(B+10+4*(2*H)))/2)
    (hw : ((marked G blank A Z m s).card:ℝ) ≤ Fintype.card V/ℓ^16) :
    (((tested s blank Z).filter (low G blank A Z m u s)).card:ℝ) ≤
      Fintype.card V/(d*ℓ^6) := by
  let T := univ.filter (RegularB50.triangle G)
  let W := marked G blank A Z m s
  have hb : (tested s blank Z).filter (low G blank A Z m u s) ⊆ T ∪ crowded G W d ℓ := by
    intro x hx
    by_contra ho
    obtain ⟨ht,he⟩ := not_or.mp (mt mem_union.mpr ho)
    have ht' : ¬ RegularB50.triangle G x := fun e => ht (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact (h.exclude hm hH hu hx ht' he).not_ge (load_uniform h hm hmH)
  have hc := deviate96_set h.centred W h.dpos h.lpos
    (hw.trans (tolerance96_short h.large (Nat.cast_nonneg _)))
  refine (Nat.cast_le.mpr ((card_le_card hb).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  refine le_trans (add_le_add le_rfl hc) ?_
  refine le_trans ?_ (tolerance96_colour h.large h.degree (Nat.cast_nonneg _) h.triangles)
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity)) h.dpos.le) _

end PaperB.Redraw93
#print axioms PaperB.Redraw93.load_inv
#print axioms PaperB.Redraw93.load_uniform
#print axioms PaperB.Redraw93.Frame96.late
