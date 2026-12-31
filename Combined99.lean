module
public import Reduced99
public import Event99
public import Area99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

variable [Fintype V] {Z : Finset V}

/-- With the pinned sites included, the active fraction is exactly
the one used in the short-list argument. -/
theorem fraction99 [Nonempty V] (z : V → Option (Fin p)) :
    1-fractionOf (exterior z none) = ((active z none).card:ℝ)/Fintype.card V := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [fractionOf,active,card_compl,Nat.cast_sub (card_le_univ _)]
  field_simp

theorem personal99 (z : V → Option (Fin p)) (he : active z none \ Z = S)
    (x : V) (hcard : (G.nb x ∩ Z).card ≤ h) :
    (personal98 G none z S x).card ≤ h := by
  have hsub : personal98 G none z S x ⊆ (G.nb x ∩ Z).image z := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨hyx,hy⟩ := mem_sdiff.mp hy
    have hz : y ∈ Z := by
      by_contra hn
      apply hy
      rw [← he]
      exact mem_sdiff.mpr ⟨mem_active.mpr hne,hn⟩
    exact mem_image_of_mem z (mem_inter.mpr ⟨hyx,hz⟩)
  exact (card_le_card hsub).trans (card_image_le.trans hcard)

theorem threshold99 (hl : 10^36 ≤ ℓ) (hk : h+4 ≤ RangeF50.threshold ℓ) :
    (h:ℝ) ≤ ℓ := by
  have hh : h ≤ RangeF50.threshold ℓ := by omega
  have hu : (RangeF50.threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by linarith)
  linarith only [hl,hu,Nat.cast_le (α:=ℝ) |>.mpr hh]
/-- The branch is selected by the free size, while the upper bound
on the active size also counts the remaining prescribed colours. -/
theorem combined99 [Nonempty V] (hg : ready99 d G) (hq : eligible d (log d) q)
    (hj : j < deletionLimit q) (z : V → Option (Fin (q-j)))
    (A : V → Finset (Option (Fin (q-j)))) (i : Fin (q-j))
    (hs : Admissible G none A z) (he : active z none \ Z = S)
    (ha : ∀ x ∉ Z, A x = univ) (hf : ∀ x ∈ Z, A x = {z x})
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (hk : h+4 ≤ RangeF50.threshold (log d))
    (hclosed : ∀ x ∈ S, (G.nb x ∩ Z).card ≤ h)
    (hsize : ((active z none).card:ℝ)/Fintype.card V ≤ 1-(j:ℝ)/deletionLimit q) :
    ∃ v, Reach G none A z v ∧ (∀ x ∈ S, v x ≠ some i) ∧ (∀ x ∉ S, v x = z x) := by
  obtain ⟨⟨hstage,hsmall,_,_,hspec⟩,hact,_,hr,H,hn⟩ := hg
  have hsub : S ⊆ active z none := by rw [← he]; exact sdiff_subset
  have ht : (S.card:ℝ)/Fintype.card V ≤ ((active z none).card:ℝ)/Fintype.card V :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)
  rcases le_total ((S.card:ℝ)/Fintype.card V) (1-100/log d) with hlo|hhi
  · refine reduced99 H hn hr hspec hsmall hact le_rfl hq hj hlo (ht.trans hsize) z A i hs
      (fun _ hx => mem_active.mp (hsub hx)) ?_ hk
      (fun x hx => personal99 z he x (hclosed x hx))
    intro x hx
    rw [← he] at hx
    exact ha x (mem_sdiff.mp hx).2
  have hz' : (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10) := by
    have hd := H.hd
    have hl := H.hℓ
    apply hz.trans
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hd]) (by positivity))
  have hban (x : V) (hx : x ∈ active z none \ Z) :
      (((G.nb x ∩ Z).image z).card:ℝ) ≤ log d := by
    rw [he] at hx
    exact (Nat.cast_le.mpr (card_image_le.trans (hclosed x hx))).trans (threshold99 H.min hk)
  rw [← fraction99] at ht hsize
  obtain ⟨v,hv,_,hc,ho⟩ := hstage q hq j hj z Z A hs hz' ha hf (hhi.trans ht) hsize
    hban i ∅ (empty_subset _) (by simp) (by simp)
  rw [he,sdiff_empty] at hc
  rw [he] at ho
  exact ⟨v,hv,hc,ho⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.fraction99
#print axioms PaperB.Clear97.personal99
#print axioms PaperB.Clear97.threshold99
#print axioms PaperB.Clear97.combined99
