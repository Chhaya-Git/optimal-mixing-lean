module
public import TargetBN50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real SlotsBF50 RangeF50
open DefectBJ50 GraphBM50 EdgeBL50

variable {V : Type*} [Fintype V] {G : Network V} {n d Q m : ℕ} {ℓ : ℝ}

/-- The palette used before setting aside any colours for boundary sites. -/
def spare99 (Q : ℕ) := PaletteBK50.count Q + Q/20

/-- As in InsertBN50, repair the removed sites using a disjoint block of
colours. Keep the exact number of colours in the two blocks. -/
theorem insert99 (H : Range (Fintype.card V) d Q ℓ) (spec : Centred45.residual G d)
    {S : Finset V} (hs : (S.card:ℝ) ≤ Fintype.card V/ℓ^13)
    (g : V → Fin (PaletteBK50.count Q)) (hg : PartialZ50.proper G Sᶜ g) :
    Nonempty (G.State (Fin (spare99 Q))) := by
  have H' : Range (Fintype.card V) d (Fintype.card (Fin Q)) ℓ := by simpa using H
  have hreserve := InsertBN50.reserve H
  have hpos : 0 < Q/20 := Nat.cast_pos.mp
    ((by positivity : 0 ≤ (Q:ℝ)/50).trans_lt hreserve)
  let _ : Nonempty (Fin (Q/20)) := ⟨⟨0,hpos⟩⟩
  have he (T : Finset V) (ht : T ⊆ S) (hne : T.Nonempty) :
      ∃ x ∈ T, (G.nb x ∩ T).card < (univ : Finset (Fin (Q/20))).card := by
    obtain ⟨x,hx,hdeg⟩ := InsertBN50.vertex H' spec
      ((Nat.cast_le.mpr (card_le_card ht)).trans hs) hne
    rw [Fintype.card_fin] at hdeg
    refine ⟨x,hx,?_⟩
    rw [card_univ, Fintype.card_fin]
    exact Nat.cast_lt.mp (hdeg.trans hreserve)
  obtain ⟨f,hf,_⟩ := PartialZ50.greedy (G:=G)
    (L:=fun _ => (univ : Finset (Fin (Q/20)))) he
  let w : V → Fin (PaletteBK50.count Q) ⊕ Fin (Q/20) :=
    fun x => if x ∈ S then Sum.inr (f x) else Sum.inl (g x)
  refine ⟨fun x => finSumFinEquiv (w x),?_⟩
  intro x y hy
  apply finSumFinEquiv.injective.ne
  by_cases hx : x ∈ S <;> by_cases hz : y ∈ S <;> simp [w,hx,hz]
  · exact hf _ hx _ hy hz
  exact hg _ (mem_compl.mpr hx) _ hy (mem_compl.mpr hz)

theorem repair99 [Nonempty (Fin (PaletteBK50.count Q))]
    (H : Range (Fintype.card V) d Q ℓ) (e : Deals V d m) (hs : Simple (source e) univ)
    (spec : Centred45.residual (network (source e)) d)
    (hz : (defects (Fin (PaletteBK50.count Q)) e:ℝ) ≤ Fintype.card V/ℓ^13) :
    Nonempty ((network (source e)).State (Fin (spare99 Q))) := by
  obtain ⟨g,hg⟩ := obtain_min (Fin (PaletteBK50.count Q)) e
  have he : (RepairBN50.removed e g).card ≤ defects (Fin (PaletteBK50.count Q)) e :=
    card_image_le.trans_eq hg.symm
  exact insert99 H spec ((Nat.cast_le.mpr he).trans hz) g (RepairBN50.outside e g hs)

/-- Keep the sharper reserve size throughout the conditioning argument
of TargetBN50.probability. -/
theorem small99 (H : Range (Fintype.card V) d Q ℓ) (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬(Centred45.residual G d → Nonempty (G.State (Fin (spare99 Q))))) ≤
      TargetBN50.error (Fintype.card V) d ℓ := by
  obtain ⟨m,hm⟩ := hm
  rw [← two_mul] at hm
  have hk := (PaletteBK50.fit H).min
  let _ : Nonempty (Fin (PaletteBK50.count Q)) := ⟨⟨0,by omega⟩⟩
  have hv := TinyM50.order H.data
  apply le_of_mul_le_mul_left _ (exp_pos (-4*(d:ℝ)^2))
  refine (SimpleBM50.conditioning (Nat.cast_pos.mp H.data.hd) hm (by omega) _).trans ?_
  have he : exp (-4*(d:ℝ)^2)*TargetBN50.error (Fintype.card V) d ℓ =
      exp (-(8*(d:ℝ)^2)-BudgetBK50.rate (Fintype.card V) d ℓ/100) := by
    rw [TargetBN50.error,← exp_add]
    congr 1
    ring
  rw [he]
  refine (TargetBN50.mono ?_).trans (ConcentrationBK50.probability H hm)
  rintro e ⟨hs,hf⟩
  by_contra! hz
  exact hf (fun spec => repair99 H e hs spec hz)

/-- The concentration budget alone absorbs n/d². -/
theorem error99 (H : Range n d Q ℓ) :
    TargetBN50.error n d ℓ ≤ (d:ℝ)^2/n := by
  have hd := H.data.hd
  have hn := H.data.hn
  have h₁ : (n:ℝ)/d^2 ≤ BudgetBK50.rate n d ℓ/100 := by
    have h := BudgetBK50.scale H
    unfold BudgetBK50.unitCost at h
    linarith only [h,show 0 ≤ (n:ℝ)/d^2 by positivity]
  have h₂ : (n:ℝ)/d^2 ≤ exp (4*(d:ℝ)^2+BudgetBK50.rate n d ℓ/100) := by
    linarith only [h₁,sq_nonneg (d:ℝ), add_one_le_exp
      (4*(d:ℝ)^2+BudgetBK50.rate n d ℓ/100)]
  rw [TargetBN50.error, ← neg_add', exp_neg, inv_eq_one_div]
  rw [div_le_div_iff₀ (exp_pos _) hn,one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h₂

theorem small99_bound (H : Range (Fintype.card V) d Q ℓ)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬(Centred45.residual G d → Nonempty (G.State (Fin (spare99 Q))))) ≤
      (d:ℝ)^2/Fintype.card V :=
  (small99 H hm).trans (error99 H)

theorem error99_fifth (H : Range n d Q ℓ) :
    TargetBN50.error n d ℓ ≤ (d:ℝ)^5/n :=
  (error99 H).trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [H.data.hl,H.data.high]) (by decide))
    (Nat.cast_nonneg _))

end PaperB.Clear97
#print axioms PaperB.Clear97.small99_bound
#print axioms PaperB.Clear97.error99_fifth
#print axioms PaperB.Clear97.insert99
#print axioms PaperB.Clear97.repair99
#print axioms PaperB.Clear97.small99
#print axioms PaperB.Clear97.error99
