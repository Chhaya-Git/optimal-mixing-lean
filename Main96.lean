module
public import Slack96
public import MaskBound96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

open Tables92

/-- Section 9, conditional on a numerical ladder and the corresponding
small-mean implication at the first redraw. The two conclusions refer
to the same state, reachable from the specified initial assignment. -/
theorem conditional_target [Nonempty V] {d q j : ℕ} {C₀ : ℝ}
    (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) (hc' : 0 ≤ C₀)
    (hg : graphReady d C₀ choiceB G)
    (hu : ObserveU50.Classes G (log d)) (he : Centred45.residual G d)
    (hq : Penalty87.eligible d (log d) q) (hj : j < deletionLimit q)
    (c : V → Option (Fin (q-j))) (Z : Finset V) (A : V → Finset (Option (Fin (q-j))))
    (hs : Admissible G none A c)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10))
    (ha : ∀ x ∉ Z, A x = univ)
    (ht : 1-C₀/log d ≤ 1-fractionOf (exterior c none))
    (ht' : 1-fractionOf (exterior c none) ≤ 1-(j:ℝ)/deletionLimit q)
    (P : Ladder96 (log d) (2+4*C₀))
    (hgrid : ∀ w : Class G none A c,
      ((marked G none A Z (c₃ choiceB*log d) w.val).card:ℝ) ≤ Fintype.card V/200 →
      P.smallMeans G none A Z (c₃ choiceB*log d) w.val)
    (i : Option (Fin (q-j))) :
    ∃ t, Reach G none A c t ∧
      ((marked G none A Z P.last t).card:ℝ) ≤ Fintype.card V/(log d)^16 ∧
      (((marked G none A Z P.last t).filter fun x => t x = i).card:ℝ) ≤
        Fintype.card V/((d:ℝ)*(log d)^4) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd₀ := zero_lt_one.trans hd'
  have hl : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) (log_pos hd'),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),choice.1,hbig]
  have hℓ : 0 < log (d:ℝ) := log_pos hd'
  have hb : inBand d q := ⟨hq.1,hq.2.1⟩
  obtain ⟨hp,hload,hB⟩ := palette96 hl hc hc' hb hj ht ht'
  have hcard : (Fintype.card (Option (Fin (q-j))):ℝ)-1 = ((q-j:ℕ):ℝ) := by simp
  have hframe : Frame96 G A Z d (log d) (2+4*C₀) := by
    refine ⟨hl,(exp_log hd₀).symm,fun x => by rw [hr x],by rwa [hcard],by rwa [hcard],
      hB,ha,?_,he⟩
    have htri := hg.2.2
    rw [mass_eq_card] at htri
    exact ((le_div_iff₀' hd₀).mpr htri).trans_eq (by field_simp)
  obtain ⟨F,hf,hgood,_⟩ := component_of hg hu hr hd hn hbig hc q hq j hj c Z A hs hz ha ht ht'
  refine P.reach (m:=c₃ choiceB*log d) hframe hd hr hn hz hu hs F hf ?_ i
  intro w hw
  apply hgrid
  have hminor : (Z.card:ℝ) ≤ Fintype.card V/1000 := by
    refine hz.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) ?_)
    have hl₁ : 1000 ≤ (log (d:ℝ))^10 := by
      exact (show 1000 ≤ log (d:ℝ) by linarith only [hl]).trans
        (le_self_pow₀ (by linarith only [hl]) (by decide : 10 ≠ 0))
    exact hl₁.trans (le_mul_of_one_le_left (by positivity) hd'.le)
  unfold marked
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  linarith only [hminor,hgood w hw,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.conditional_target
