module
public import GrowCover101v103
public import GrowCut101v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50
set_option maxHeartbeats 1500000
variable {n d q : ℕ} {K : ℝ}

def zone104 (n d q : ℕ) (K : ℝ) : Prop :=
  RangeF50.Range n d q (log d) ∧ log d/2 ≤ (d:ℝ)/q ∧
    (q:ℝ)*exp (-((d:ℝ)/q)) ≤ K*log d

theorem band104 (hq : zone104 n d q K) (hK : 1 ≤ K)
    (hc : ChooseH50.cap K radius101_wide ≤ log d) :
    BandH50.Band n d q (log d) K radius101_wide (ChooseH50.slack (log d) K radius101_wide)
      (ChooseH50.cap K radius101_wide) ∧
      1/log d ≤ ChooseH50.slack (log d) K radius101_wide :=
  ChooseH50.band hK radius_ge101_wide hq.1.data hq.1.colors hq.2.1 hq.1.ratio hq.2.2 hc

variable {V : Type*} [Fintype V] {G : Network V}

def allCover104 (G : Network V) (d : ℕ) (K : ℝ) : Prop :=
  ∀ q, zone104 (Fintype.card V) d q K → CoverB50.cover G q radius101_wide (log d)
    (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide)

/-- The exponential cost for each palette permits a union over at most d palettes. -/
theorem cover_prob104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hK : 1 ≤ K) (hc : ChooseH50.cap K radius101_wide ≤ log d) :
    uniform d (fun G : Network V => ¬allCover104 G d K) ≤
      6*(d:ℝ)^2/Fintype.card V := by
  let E := (Icc 1 d).filter (fun q => zone104 (Fintype.card V) d q K)
  let bad := fun q (G : Network V) => ¬CoverH50.all G q (log d) radius101_wide
    (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide)
  have hb (G : Network V) (h : ¬allCover104 G d K) : ∃ q ∈ E, bad q G := by
    unfold allCover104 at h
    push Not at h
    obtain ⟨q,hq,h⟩ := h
    have D := (band104 hq hK hc).1
    have hl : 1 ≤ (d:ℝ)/q := le_trans (by linarith only [H.hl]) D.lower
    have hu : q ≤ d := Nat.cast_le (α:=ℝ) |>.mp
      (by simpa using (le_div_iff₀ (Nat.cast_pos.mpr D.colors : (0:ℝ)<q)).mp hl)
    exact ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨D.colors,hu⟩,hq⟩,fun he => h he.2⟩
  have hsize : exp (-ScopeH50.size (Fintype.card V) d (log d)) ≤
      (d:ℝ)/Fintype.card V := by
    have h := H.price
    rw [exp_neg,H.log,← div_eq_mul_inv] at h
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) H.hn,one_mul]
    exact (div_le_iff₀' H.hd).mp (h.trans (by linarith only [add_one_le_exp (ScopeH50.size (Fintype.card V) d (log d))]))
  have he (q : ℕ) (hq : q ∈ E) :
      uniform d (bad q) ≤ 6*((d:ℝ)/Fintype.card V) :=
    (CoverH50.probability (band104 (mem_filter.mp hq).2 hK hc).1).trans
      (mul_le_mul (by norm_num) hsize (exp_pos _).le (by norm_num))
  have hcard : E.card ≤ d :=
    (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hu := (UnionH50.union d E bad hb).trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul] at hu
  exact (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (by positivity))).trans_eq (by ring)

theorem cut104 {R : ℝ} (hq : zone104 (Fintype.card V) d q K) (hr : 1 ≤ R)
    (h₁ : 32*1024*R ≤ log (log d)) (h₂ : 6400000*1024*(AtomBudget50.cap R)^2 ≤ log d)
    (hc : CutsC50.Lower G (log d) 1024) : Column50.Cut G q R (log d) := by
  have H := hq.1.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hp := (le_div_iff₀ hq.1.hq).mp hq.2.1
  refine TransferC50.cut hq.1.colors (by linarith only [H.hl]) (zero_le_one.trans hr) hc h₁ ?_
  rw [H.log]
  linarith only [hp,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) q)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.band104
#print axioms PaperB.Redraw93.cover_prob104
#print axioms PaperB.Redraw93.cut104
