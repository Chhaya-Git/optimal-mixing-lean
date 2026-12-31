module
public import Poor105
public import UnionH50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50
variable {V : Type*} [Fintype V] {d : ℕ}

def above105 (n d q : ℕ) : Prop :=
  RangeF50.Range n d q (log d) ∧ (log (d:ℝ))^20 ≤ mean105 d q

def long105 (d : ℕ) (G : Network V) : Prop :=
  ∀ q, above105 (Fintype.card V) d q →
    BoundsE50.Poor G (Fin q) (1/(log d)^16) (cutoff105 d q)

theorem long_prob105 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬long105 d G) ≤ 2*(d:ℝ)/Fintype.card V := by
  let S := (Icc 1 (2*d)).filter (above105 (Fintype.card V) d)
  let bad (q : ℕ) (G : Network V) :=
    ¬BoundsE50.Poor G (Fin q) (1/(log d)^16) (cutoff105 d q)
  have hu (G : Network V) (h : ¬long105 d G) : ∃ q ∈ S, bad q G := by
    unfold long105 at h
    push Not at h
    obtain ⟨q,hq,h⟩ := h
    exact ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.1.colors,hq.1.upper⟩,hq⟩,h⟩
  have hx : exp (-((Fintype.card V:ℝ)*log d/50)) ≤ 1/(Fintype.card V:ℝ) := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le H.hn
    linarith only [H.hn,mul_le_mul_of_nonneg_left H.hl H.hn.le,
      add_one_le_exp ((Fintype.card V:ℝ)*log d/50)]
  have fee (q : ℕ) (hq : q ∈ S) : uniform d (bad q) ≤ 1/(Fintype.card V:ℝ) := by
    obtain ⟨hr,hM⟩ := (mem_filter.mp hq).2
    exact (poor105 hr hM hm).trans hx
  have hs : S.card ≤ 2*d := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have h := (UnionH50.union d S bad hu).trans (sum_le_sum fee)
  rw [sum_const,nsmul_eq_mul] at h
  apply (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))).trans
  push_cast
  exact le_of_eq (by ring)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.long_prob105
