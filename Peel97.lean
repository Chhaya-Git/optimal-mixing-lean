module
public import Main97

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93

variable {V : Type*} [Fintype V] {G : Network V} {d p : ℝ}

/-- The part of D left after simultaneously removing all sites with
at most p/2 neighbours in D. -/
def remainder (G : Network V) (p : ℝ) (D : Finset V) :=
  D.filter fun x => p/2 < ((G.nb x ∩ D).card:ℝ)

theorem peel97 (hc : Centred45.residual G d) (hd : 0 < d) (hp : 0 < p)
    (D : Finset V) (h : d/Fintype.card V*D.card ≤ p/4) :
    ((remainder G p D).card:ℝ) ≤ 1600*d*D.card/p^2 := by
  let f := fun y => if y ∈ D then (1:ℝ) else 0
  have hsum (U : Finset V) : (∑ y ∈ U, f y) = ((U ∩ D).card:ℝ) := by
    unfold f
    rw [← sum_filter, show U.filter (· ∈ D) = U ∩ D by ext; simp]
    simp
  have hb : ∑ y, (f y)^2 ≤ (D.card:ℝ) := by
    have hsq (y : V) : (f y)^2 = f y := by unfold f; split <;> norm_num
    simp only [hsq, hsum, univ_inter, le_refl]
  have hm : d/Fintype.card V*(∑ y, f y) ≤ p/2/2 := by
    rw [hsum,univ_inter]
    linarith only [h]
  have h₁ := deviate96 hc f hd.le (by positivity : 0 < p/2) hb hm
  simp only [hsum] at h₁
  refine le_trans ?_ (h₁.trans_eq (by ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-- Reapplying the same estimate to any remaining set gives a legal
single-vertex deletion throughout the serial stage. -/
theorem peel97_vertex (hc : Centred45.residual G d) (hd : 0 < d) (hp : 0 < p)
    (D : Finset V) (h : d/Fintype.card V*D.card ≤ p/4) (hgap : 1600*d < p^2)
    (U : Finset V) (hu : U ⊆ D) (hne : U.Nonempty) :
    ∃ x ∈ U, ((G.nb x ∩ U).card:ℝ) ≤ p/2 := by
  have hsmall : d/Fintype.card V*U.card ≤ p/4 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) (by positivity)).trans h
  have hpos : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hlt : ((remainder G p U).card:ℝ) < U.card := by
    apply lt_of_le_of_lt (peel97 hc hd hp U hsmall)
    rw [div_lt_iff₀ (by positivity), mul_comm (U.card:ℝ)]
    exact mul_lt_mul_of_pos_right hgap hpos
  by_contra! hbad
  have he : remainder G p U = U := filter_true_of_mem hbad
  rw [he] at hlt
  exact lt_irrefl _ hlt

theorem peel97_size (hc : Centred45.residual G d) (hd : 0 < d) (hp : 0 < p)
    (D : Finset V) (h : d/Fintype.card V*D.card ≤ p/4) {ℓ : ℝ}
    (hl : 0 < ℓ) (hD : (D.card:ℝ) ≤ Fintype.card V/ℓ^16) (hload : d/p ≤ 2*ℓ) :
    ((remainder G p D).card:ℝ) ≤ 6400*Fintype.card V/(d*ℓ^14) := by
  apply (peel97 hc hd hp D h).trans
  calc
    _ = 1600*(d/p)^2*D.card/d := by field_simp
    _ ≤ 1600*(2*ℓ)^2*(Fintype.card V/ℓ^16)/d := by gcongr
    _ = _ := by field_simp; ring

end PaperB.Clear97
#print axioms PaperB.Clear97.peel97
#print axioms PaperB.Clear97.peel97_vertex
#print axioms PaperB.Clear97.peel97_size

namespace PaperB.Clear97
open Finset Real
open scoped Classical

/-- The load and size estimates of the target state discharge both
numerical conditions required for the two deletion stages. -/
theorem peel97_conditions {V : Type*} [Fintype V] [Nonempty V] {d p ℓ : ℝ}
    (hd : d = exp ℓ) (hp : 0 < p) (hl : 10^36 ≤ ℓ)
    (D : Finset V) (hD : (D.card:ℝ) ≤ Fintype.card V/ℓ^16) (hload : d/p ≤ 2*ℓ) :
    d/Fintype.card V*D.card ≤ p/4 ∧ 1600*d < p^2 := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hdp := (div_le_iff₀ hp).mp hload
  constructor
  · calc
      _ ≤ d/Fintype.card V*(Fintype.card V/ℓ^16) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = d/ℓ^16 := by field_simp
      _ ≤ 2*ℓ*p/ℓ^16 := div_le_div_of_nonneg_right hdp (by positivity)
      _ ≤ p/4 := by
        field_simp
        linarith only [hl, le_self_pow₀ hl₁ (by decide : 15 ≠ 0)]
  · have hlarge : 6400*ℓ^2 < d := by
      rw [hd]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (by positivity))
        (MarginU50.power hl (by decide : 2 ≤ 100))
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity : 0 ≤ d/(2*ℓ))
      ((div_le_iff₀' (by positivity)).mpr hdp) 2)
    field_simp
    linarith only [hlarge]

theorem peel97_auto {V : Type*} [Fintype V] [Nonempty V] {G : Network V}
    {d p ℓ : ℝ} (hc : Centred45.residual G d) (hd : d = exp ℓ)
    (hp : 0 < p) (hl : 10^36 ≤ ℓ) (D : Finset V)
    (hD : (D.card:ℝ) ≤ Fintype.card V/ℓ^16) (hload : d/p ≤ 2*ℓ) :
    ((remainder G p D).card:ℝ) ≤ 6400*Fintype.card V/(d*ℓ^14) ∧
      ∀ U ⊆ D, U.Nonempty → ∃ x ∈ U, ((G.nb x ∩ U).card:ℝ) ≤ p/2 := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  obtain ⟨h,hgap⟩ := peel97_conditions hd hp hl D hD hload
  exact ⟨peel97_size hc hd₀ hp D h (by linarith only [hl]) hD hload,
    peel97_vertex hc hd₀ hp D h hgap⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.peel97_conditions
#print axioms PaperB.Clear97.peel97_auto
