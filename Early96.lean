module
public import Late96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

variable [Nonempty V]

omit [Nonempty V] in
theorem inv_square (G : Network V) (blank : C) (A : V → Finset C)
    (s : V → C) : (∑ y, (invSize G blank A s y)^2) ≤ (Fintype.card V:ℝ) := by
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      simpa using pow_le_pow_left₀ (invSize_nonneg G blank A s y) (invSize_le_one G blank A s y) 2
    _ = _ := by simp

/-- First final redraw. Bound the exceptional centres by charging
triangle centres and two centred adjacency deviations. -/
theorem Frame96.early (h : Frame96 G A Z d ℓ B) (hH : 1 ≤ H)
    (hu : 2*u ≤ ℓ*exp (-(B+10+4*(2*H)))/2)
    (hw : ((marked G blank A Z 2 s).card:ℝ) ≤ Fintype.card V/(2*ℓ^2))
    (hinv : (∑ y, invSize G blank A s y) ≤ H*Fintype.card V/(2*ℓ)) :
    (((tested s blank Z).filter (low G blank A Z 2 u s)).card:ℝ) ≤
      ℓ^5*Fintype.card V/d := by
  let T := univ.filter (RegularB50.triangle G)
  let W := marked G blank A Z 2 s
  let K := univ.filter (fun x => H*d/ℓ < ∑ y ∈ G.nb x, invSize G blank A s y)
  have hℓ := h.lpos
  have hd := h.dpos
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hH' := zero_lt_one.trans_le hH
  have hb : (tested s blank Z).filter (low G blank A Z 2 u s) ⊆ T ∪ crowded G W d ℓ ∪ K := by
    intro x hx
    by_contra ho
    obtain ⟨htw,hk⟩ := not_or.mp (mt mem_union.mpr ho)
    obtain ⟨ht,he⟩ := not_or.mp (mt mem_union.mpr htw)
    have ht' : ¬ RegularB50.triangle G x := fun e => ht (mem_filter.mpr ⟨mem_univ _,e⟩)
    have hc := h.exclude le_rfl hH'.le hu hx ht' he
    exact hk (mem_filter.mpr ⟨mem_univ _,hc.trans_le (load_inv _ _ _ _ _ _ _)⟩)
  have hc := deviate96_set h.centred W hd hℓ hw
  have hmean : d/Fintype.card V * (∑ y, invSize G blank A s y) ≤ H*d/ℓ/2 := by
    refine (mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ d/Fintype.card V)).trans_eq ?_
    field_simp
  have hk := deviate96 h.centred _ hd.le (by positivity) (inv_square G blank A s) hmean
  have hW : (W.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ W)
  have hc' := hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 400*ℓ^4)) hd.le)
  have hcards := (card_le_card hb).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  refine le_trans (Nat.cast_le.mpr hcards) ?_
  rw [Nat.cast_add,Nat.cast_add]
  exact (add_le_add (add_le_add le_rfl hc') hk).trans
    (tolerance96_all h.large h.degree hn.le h.triangles hH)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.inv_square
#print axioms PaperB.Redraw93.Frame96.early
