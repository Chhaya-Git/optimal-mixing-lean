module
public import Typical95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92
variable {V : Type*} [Fintype V]

/-- The first conclusion of Section 9 before the grid argument. The
fractional bound holds separately inside every reachable class. -/
def component_bound (d : ℕ) (C₀ : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, Penalty87.eligible d ℓ q →
    ∀ j : ℕ, j < deletionLimit q →
    ∀ (s : V → Option (Fin (q-j))) (Z : Finset V) (A : V → Finset (Option (Fin (q-j)))),
      Admissible G none A s →
      (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
      (∀ x ∉ Z, A x = univ) →
      let t := 1 - fractionOf (exterior s none)
      let good := fun c => (((active c none).filter
        (short G none A (c₃ choiceB*ℓ) c)).card:ℝ) ≤ 2*(Fintype.card V:ℝ)/1000
      1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
      ∃ E : Finset (Class G none A s),
        (E.card:ℝ) ≤ 6404*(d:ℝ)^5*ℓ^2/Fintype.card V * Fintype.card (Class G none A s) ∧
        (∀ w ∉ E, good w.val) ∧ (∃ c, Reach G none A s c ∧ good c)

theorem component_of [Nonempty V] {d : ℕ} {C₀ : ℝ} {G : Network V}
    (h : graphReady d C₀ choiceB G) (hu : ObserveU50.Classes G (log d))
    (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) : component_bound d C₀ G := by
  have hB := choice.1
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hl' : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) (log_pos hd'), log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hB, hbig]
  obtain ⟨hl,hredraw⟩ := h.redraw_of hr hd hB choice.2 hbig hc
  unfold component_bound
  intro ℓ q hq j hj s Z A hs hz ha t good ht ht'
  have hband : inBand d q := ⟨hq.1,hq.2.1⟩
  obtain ⟨hqd,hx⟩ := palette95 hd hl' hband
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq.1)
  have hp : (Fintype.card (Option (Fin (q-j))):ℝ) ≤ 2*d := by
    rw [Fintype.card_option,Fintype.card_fin]
    have hm : (q:ℝ) ≤ d := by
      linarith only [hqd,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q)]
    have hmq : q ≤ d := Nat.cast_le.mp hm
    exact_mod_cast (show q-j+1 ≤ 2*d by omega)
  obtain ⟨E,he,hte⟩ := typical hs hr hd hl hu hq' hqd hp (c₃ choiceB*ℓ)
  have hg : ∀ w ∉ E, good w.val := by
    intro w hw
    have hext : exterior w.val none = exterior s none := by
      ext y
      simp only [exterior, mem_filter, w.property.blank_eq y]
    obtain ⟨hcol,h₁,h₂⟩ := hte w hw
    exact hredraw q hq j hj w.val Z A (w.property.valid hs).proper hz ha
      (by rw [hext]; exact ht) (by rw [hext]; exact ht') hcol h₁ h₂
  refine ⟨E,he,hg,?_⟩
  let _ : Nonempty (Class G none A s) := class_nonempty G none A s
  have hfra := frac_lt hd'.le (by linarith only [hl]) hn hx
  have hlt := he.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr Fintype.card_pos) hfra)
  have e : E.card < (univ : Finset (Class G none A s)).card := by
    rw [card_univ]
    exact Nat.cast_lt.mp hlt
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card e
  exact ⟨w.val,w.property,hg w hw⟩

end PaperB.Redraw93
#print axioms PaperB.Redraw93.component_of
