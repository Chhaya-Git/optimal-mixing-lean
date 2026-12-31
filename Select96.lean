module
public import Colour96
public import Family95

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real

private theorem select_cost {d n ℓ a : ℝ} (hd : 1 ≤ d) (hn : 0 < n)
    (hl : 1 ≤ ℓ) (ha : a ≤ n) (hs : d^6*ℓ ≤ n) (hp : 10^6*ℓ^9 ≤ d) :
    6404*d^5*ℓ^2/n + d^5*ℓ^2/n + d^5*ℓ^2/n +
      a*(d+1)^3/(n/(d*ℓ^5))^2 < 1 := by
  have hd' := zero_lt_one.trans_le hd
  have hl' := zero_lt_one.trans_le hl
  have hc : a*(d+1)^3/(n/(d*ℓ^5))^2 ≤ 8*d^5*ℓ^10/n := by
    have ht : d+1 ≤ 2*d := by linarith
    calc
      _ ≤ n*(2*d)^3/(n/(d*ℓ^5))^2 := by gcongr
      _ = _ := by field_simp; ring
  have hm : 6406*d^5*ℓ^2/n ≤ 6406*d^5*ℓ^10/n := by gcongr; norm_num
  have hx : 6414*d^5*ℓ^10/n < 1 := by
    rw [div_lt_one hn]
    have hlt : 6414*ℓ^9 < d := by linarith only [hp,pow_pos hl' 9]
    linarith only [hs, mul_lt_mul_of_pos_left hlt (by positivity : 0 < d^5*ℓ)]
  rw [show 6404*d^5*ℓ^2/n + d^5*ℓ^2/n + d^5*ℓ^2/n = 6406*d^5*ℓ^2/n by ring]
  exact lt_of_le_of_lt (add_le_add hm hc) (by convert hx using 1; ring)

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → C} {G : Network V} {blank : C} {A : V → Finset C}

/-- In every component choose a state passing a grid of tests, a separate
single test, and a sharper test restricted to centres of one fixed colour.
The chosen state may depend on that colour. -/
theorem select96 [Nonempty V] (hs : Admissible G blank A s) (S Z : Finset V)
    (m : ℝ) {d : ℕ} (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hl : 10^36 ≤ log (d:ℝ)) (H : Finset ℝ) (hh : (H.card:ℝ) ≤ log d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (F : Finset (Class G blank A s))
    (hf : (F.card:ℝ) ≤ 6404*(d:ℝ)^5*(log d)^2/Fintype.card V * Fintype.card (Class G blank A s))
    (i : C) (m₁ u₁ m₂ u₂ : ℝ) :
    ∃ w : Class G blank A s, w ∉ F ∧
      (∀ u ∈ H, |∑ x ∈ S, gridError G blank A Z m u x w.val| ≤
        Fintype.card V/(log (d:ℝ))^20) ∧
      |∑ x ∈ S, gridError G blank A Z m₁ u₁ x w.val| ≤ Fintype.card V/(log (d:ℝ))^20 ∧
      |∑ x ∈ S, colourError G blank A Z m₂ u₂ i x w.val| ≤
        Fintype.card V/((d:ℝ)*(log d)^5) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd₀ := zero_lt_one.trans hd'
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hl₀ := log_pos hd'
  have hn₀ : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨E,he,hgrid⟩ := grid_family hs S Z m hr hd hl H hh
  obtain ⟨T,ht,htest⟩ := grid_family hs S Z m₁ hr hd hl {u₁} (by simpa using hl')
  let r := (Fintype.card V:ℝ)/((d:ℝ)*(log d)^5)
  have hr₀ : 0 < r := by unfold r; positivity
  let B := univ.filter (fun w : Class G blank A s =>
    r < |∑ x ∈ S, colourError G blank A Z m₂ u₂ i x w.val|)
  have hb := colour_tail hs S Z m₂ u₂ i hr hr₀
  have hp := MarginU50.power hl (by decide : 9 ≤ 100)
  rw [exp_log hd₀] at hp
  have hc := select_cost hd'.le hn₀ hl' (Nat.cast_le.mpr (card_le_univ S)) hn hp
  let _ : Nonempty (Class G blank A s) := class_nonempty G blank A s
  have hlt : (F ∪ E ∪ T ∪ B).card < (univ : Finset (Class G blank A s)).card := by
    rw [card_univ]
    apply (Nat.cast_lt (α:=ℝ)).mp
    have hu : (F ∪ E ∪ T ∪ B).card ≤ F.card + E.card + T.card + B.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    refine lt_of_le_of_lt (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
    refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add hf he) ht) hb) ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr Fintype.card_pos) hc
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at hw
  obtain ⟨⟨⟨hf',he'⟩,ht'⟩,hb'⟩ := hw
  exact ⟨w,hf',hgrid w he',htest w ht' u₁ (mem_singleton_self _),
    le_of_not_gt fun h => hb' (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end PaperB.Redraw93

#print axioms PaperB.Redraw93.select96
