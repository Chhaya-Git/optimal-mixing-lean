module
public import Predict96
public import Empirical96
public import Deviate96
public import Tolerances96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

/-- Assumptions for both final redraws. -/
structure Frame96 (G : Network V) (A : V → Finset C) (Z : Finset V)
    (d ℓ B : ℝ) : Prop where
  large : 10^36 ≤ ℓ
  degree : d = exp ℓ
  regular : ∀ x, ((G.nb x).card:ℝ) ≤ d
  colours : 0 < (Fintype.card C:ℝ)-1
  load : d/((Fintype.card C:ℝ)-1) ≤ ℓ-2*log ℓ+B
  slack : B ≤ ℓ
  masks : ∀ x ∉ Z, A x = univ
  triangles : ((univ.filter (RegularB50.triangle G)).card:ℝ) ≤ Fintype.card V/(d^2*ℓ^2)
  centred : Centred45.residual G d

variable {d ℓ B H : ℝ}

def tested (s : V → C) (blank : C) (Z : Finset V) := active s blank \ Z

def crowded (G : Network V) (W : Finset V) (d ℓ : ℝ) :=
  univ.filter fun x => d/ℓ^2 < ((G.nb x ∩ W).card:ℝ)

omit [DecidableEq C] in
theorem Frame96.dpos (h : Frame96 G A Z d ℓ B) : 0 < d :=
  h.degree.symm ▸ exp_pos ℓ

omit [DecidableEq C] in
theorem Frame96.lpos (h : Frame96 G A Z d ℓ B) : 0 < ℓ :=
  lt_of_lt_of_le (by norm_num) h.large

omit [DecidableEq C] in
theorem Frame96.small (h : Frame96 G A Z d ℓ B) : 1 ≤ d/ℓ^2 := by
  have hpow := MarginU50.power h.large (by decide : 2 ≤ 100)
  rw [← h.degree] at hpow
  exact (le_div_iff₀ (sq_pos_of_pos h.lpos)).mpr (by linarith only [hpow,sq_nonneg ℓ])

/-- A low-prediction centre lies on a triangle, has too many
marked neighbours, or has excessive reciprocal mass. -/
theorem Frame96.exclude (h : Frame96 G A Z d ℓ B) (hm : 2 ≤ m)
    (hH : 0 ≤ H) (hu : 2*u ≤ ℓ*exp (-(B+10+4*(2*H)))/2)
    (hx : x ∈ (tested s blank Z).filter (low G blank A Z m u s))
    (ht : ¬RegularB50.triangle G x)
    (hw : x ∉ crowded G (marked G blank A Z m s) d ℓ) :
    H*d/ℓ < loadCost G blank A Z m x s := by
  by_contra! hcost
  obtain ⟨hx',_,hb⟩ := mem_filter.mp hx
  have hi : Independent44.Indep G (G.nb x) := not_not.mp ht
  have hcount : ((G.nb x ∩ marked G blank A Z m s).card:ℝ) ≤ d/ℓ^2 :=
    le_of_not_gt fun hm' => hw (mem_filter.mpr ⟨mem_univ _,hm'⟩)
  exact hb.not_ge (hu.trans (predict96 (by linarith only [h.large]) h.degree h.small
    h.colours (by linarith) h.load h.slack hH (h.regular x) hi hm
    (h.masks x (mem_sdiff.mp hx').2) hcount hcost))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Frame96.exclude
