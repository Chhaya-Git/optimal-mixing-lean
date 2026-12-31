module
public import FixedProbability104

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real RangeF50 EnsembleY50
set_option maxHeartbeats 1500000
variable {n q d m N : ℕ} {ℓ : ℝ} {V : Type*} [Fintype V]

def allFixed104 (G : Network V) (d : ℕ) : Prop :=
  ∀ q, RangeF50.Range (Fintype.card V) d q (log d) → log d/2 ≤ (d:ℝ)/q →
    fixed104 G q (limit100 (Fintype.card V) d (log d)) (log d)

theorem all_fixed_prob104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hm : Even (Fintype.card V*d)) (hb : price104 ≤ log (log d)) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬allFixed104 G d) ≤
      1/(Fintype.card V:ℝ) := by
  let S := (Icc 1 d).filter (fun q => RangeF50.Range (Fintype.card V) d q (log d) ∧
    log (d:ℝ)/2 ≤ (d:ℝ)/q)
  let f := fun q (G : Network V) => Centred45.residual G d ∧ ¬fixed104 G q
    (limit100 (Fintype.card V) d (log d)) (log d)
  refine (UnionH50.union d S f ?_).trans ?_
  · rintro G ⟨hr,he⟩
    by_contra! hn'
    apply he
    intro q hq hlo
    have hu : (q:ℝ) ≤ d := by
      have h₁ : 1 ≤ (d:ℝ)/q := by linarith only [hlo,H.hl]
      simpa only [one_mul] using (le_div_iff₀ hq.hq).mp h₁
    have hs : q ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.colors,Nat.cast_le.mp hu⟩,hq,hlo⟩
    exact of_not_not (fun hf => hn' q hs ⟨hr,hf⟩)
  have hall : ∀ q ∈ S, uniform d (f q) ≤ exp (-2*Fintype.card V*log d) := by
    intro q hq
    obtain ⟨hq',hlo⟩ := (mem_filter.mp hq).2
    have hd := H.hd
    have hl := H.hℓ
    exact fixed_prob104 hq' hlo hb (Nat.floor_le (by positivity)) hm
  refine (sum_le_sum hall).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hu : S.card ≤ d := (card_filter_le _ _).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  have hd : (d:ℝ) ≤ Fintype.card V := by nlinarith only [H.graph,H.high,H.hl]
  have he : (Fintype.card V:ℝ) ≤ exp (Fintype.card V*log d) := by
    linarith only [H.hn,mul_le_mul_of_nonneg_left H.hl H.hn.le,
      add_one_le_exp ((Fintype.card V:ℝ)*log d)]
  rw [show -2*(Fintype.card V:ℝ)*log d =
      -((Fintype.card V:ℝ)*log d + Fintype.card V*log d) by ring,exp_neg,exp_add,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) H.hn,one_mul]
  exact mul_le_mul ((Nat.cast_le.mpr hu).trans (hd.trans he)) he H.hn.le (exp_pos _).le

end PaperB.Redraw93
#print axioms PaperB.Redraw93.all_fixed_prob104
