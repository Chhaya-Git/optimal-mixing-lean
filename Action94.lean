module
public import Constants94
public import Proper94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92

variable {V : Type*} [Fintype V]

def graphReady (d : ℕ) (C₀ B : ℝ) (G : Network V) : Prop :=
  countBoth d C₀ B G ∧ UpperX50.Upper G (log d) 1024 ∧
    (d:ℝ)*Rare44.mass (RegularB50.triangle G) ≤ Fintype.card V/((d:ℝ)*(log d)^2)

/-- The same graph must handle all palette sizes that pass the rapid
test, at every deletion and for every allowed choice of restrictions.
A x is univ outside the exceptional set. At exceptional sites it is
any set of permitted alternatives, possibly empty. -/
def redraw (d : ℕ) (C₀ B : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∃ hl : 2 ≤ ℓ, ∀ q, Penalty87.eligible d ℓ q →
    ∀ j : ℕ, j < deletionLimit q →
    ∀ (c : V → Option (Fin (q-j))) (Z : Finset V) (A : V → Finset (Option (Fin (q-j)))),
      (∀ x, c x ≠ none → ∀ y ∈ G.nb x, c y ≠ c x) →
      (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
      (∀ x ∉ Z, A x = univ) →
      let t := 1 - fractionOf (exterior c none)
      let fmin := 1/((q:ℝ)*ℓ^2)
      let b := c₃ B*ℓ
      let D := actual G none A c
      1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
      columns D ℓ →
      D.localTest G hl (active c none) (canChange G none A) fmin →
      D.localTest G hl (active c none) (short G none A b) fmin →
      (((active c none).filter (short G none A b c)).card:ℝ) ≤
        2*(Fintype.card V:ℝ)/1000

private lemma fraction_le {m n t : ℝ} (hm : 0 ≤ m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) : m ≤ m/(t*n)*n := by
  rw [← div_le_iff₀ hn]
  exact div_le_div_of_nonneg_left hm (by positivity) (mul_le_of_le_one_left hn.le ht')

theorem graphReady.redraw_of [Nonempty V] {d : ℕ} {C₀ B : ℝ} {G : Network V}
    (h : graphReady d C₀ B G) (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hB : 1 < B) (hcost : 4 ≤ hitRate*B) (hbig : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) : redraw d C₀ B G := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  obtain ⟨hℓ,ha,he,hb,hb'⟩ := window hB hp hbig
  have hl : 2 ≤ log (d:ℝ) := by linarith only [hℓ]
  refine ⟨hl,?_⟩
  intro q hq j hj c Z A proper hz hA t fmin b D ht ht' hm h₁ h₂
  let F := flexible G none A c
  let f := (F.card:ℝ)/(t*Fintype.card V)
  have hband : inBand d q := ⟨hq.1,hq.2.1⟩
  have hq' := mem_Icc.mp (band_size hd (by linarith only [hbig,hB]) hband)
  obtain ⟨hz',hf',ho,ho'⟩ := bad_budget hn hd'.le hℓ
    (by exact_mod_cast hq'.1 : 1 ≤ (q:ℝ)) (Nat.cast_le.mpr hq'.2)
  have ht₀ : 0 < t := by
    have hC : C₀/log d ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith only [hc,log_le_sub_one_of_pos hp,hp])
    linarith only [ht,hC]
  have ht₁ : t ≤ 1 := ht'.trans (sub_le_self _ (by positivity))
  have hF : (F.card:ℝ) ≤ f*Fintype.card V := fraction_le (by positivity) hn ht₀ ht₁
  have inside : ∀ x ∈ F, c x ≠ none := flex_inside _ _ _ _
  obtain ⟨hmin,hs⟩ := h.1.1 q hq j hj c F Z proper
    (flex_outside G none A c Z hA) inside hz ht ht'
  have hlow : fmin*Fintype.card V ≤ f*Fintype.card V :=
    mul_le_mul_of_nonneg_right hmin hn.le
  have hmiss := (omitted_sum hr F).trans h.2.2
  have hf : fraction B ≤ f := by
    by_contra! hsmall
    have hrel : B*log d*(f*Fintype.card V) < releaseCount G c none F Z (log d) := by
      rw [show B*log d*(f*Fintype.card V) = B*f*log d*Fintype.card V by ring]
      exact hs hsmall.le
    exact exclude_small G none A c Z hl hA h.2.1 hm hF hcost
      (hmiss.trans (ho.trans hlow)) hrel (by rwa [mul_comm]) h₁
  have hu := h.1.2 q hband j hj c F inside ht ht' hf
  exact le_of_not_gt (exclude_short D G none A Z hl hA h.2.1 hm (hmiss.trans ho')
    ha he hb hb' (hz.trans hz') hf' hu h₂)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.graphReady.redraw_of
