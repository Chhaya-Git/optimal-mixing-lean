module
public import Main103
public import FractionF50

@[expose] public section

/-! Uniform off-band inputs, including larger palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

def base104 (d : ℕ) (G : Network V) :=
  ∀ q, RangeF50.Range (Fintype.card V) d q (log d) →
    ActiveZ50.Active G (Fin q) (log d) ∧
    BoundsE50.Poor G (Fin q) (99/100) (RangeF50.threshold (log d))

theorem base_prob104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬base104 d G) ≤
      4*(d:ℝ)/Fintype.card V := by
  let n := Fintype.card V
  let S := (Icc 1 (2*d)).filter (fun q => RangeF50.Range n d q (log d))
  let bad (q : ℕ) (G : Network V) :=
    (Centred45.residual G d ∧ ¬ActiveZ50.Active G (Fin q) (log d)) ∨
      ¬BoundsE50.Poor G (Fin q) (99/100) (RangeF50.threshold (log d))
  have hu (G : Network V) (h : Centred45.residual G d ∧ ¬base104 d G) :
      ∃ q ∈ S, bad q G := by
    by_contra ht
    refine h.2 (fun q hq => ?_)
    have hx : q ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.colors,hq.upper⟩,hq⟩
    exact ⟨Classical.byContradiction fun hf => ht ⟨q,hx,Or.inl ⟨h.1,hf⟩⟩,
      Classical.byContradiction fun hf => ht ⟨q,hx,Or.inr hf⟩⟩
  have h1 : exp (-((n:ℝ)*log d/200)) ≤ 1/(n:ℝ) := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le H.hn
    dsimp [n]
    linarith only [H.hn,mul_le_mul_of_nonneg_left H.hl H.hn.le,add_one_le_exp ((Fintype.card V:ℝ)*log d/200)]
  have h2 : exp (-((n:ℝ)*log d/50)) ≤ 1/(n:ℝ) :=
    le_trans (exp_le_exp.mpr (by dsimp [n]; linarith only [mul_pos H.hn H.hℓ])) h1
  have fee (q : ℕ) (hq : q ∈ S) : uniform d (bad q) ≤ 2/(n:ℝ) := by
    have hq' : RangeF50.Range n d (Fintype.card (Fin q)) (log d) := by
      rw [Fintype.card_fin]; exact (mem_filter.mp hq).2
    refine (UnionH50.two d (fun _ h => h)).trans ?_
    exact (add_le_add ((ProbabilityZ50.probability hq' hm).trans h1)
      ((FractionF50.probability hq' hm).trans h2)).trans_eq (by ring)
  have hs : S.card ≤ 2*d := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have h := (UnionH50.union d S bad hu).trans (sum_le_sum fee)
  rw [sum_const,nsmul_eq_mul] at h
  apply (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))).trans
  push_cast
  dsimp [n]
  exact le_of_eq (by ring)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.base_prob104
