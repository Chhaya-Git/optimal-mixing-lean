module
public import Fast106

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


open Flags.Secant.Adaptive PaperB.Fibres
variable {κ : ℝ} {h : ℕ} (E : inputs105 G d N κ) (hκ : 10^48 ≤ κ)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 κ))

include E hκ hq hz

theorem gap_high106 [Nonempty (G.State (Fin q))] :
    Flags.Secant.Walk.Accuracy.gap G.uniform (G.siteLaw (Fin q) (κ*log d)) (1/(2*10^10)) := by
  have H := hq.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hU : sparseClosed G.nb ⌊(1/2000)*log (d:ℝ)⌋₊ (univ : Finset V)ᶜ := by
    intro x _
    rw [compl_univ,inter_empty,card_empty]
    exact Nat.floor_pos.mpr (by linarith only [H.min])
  have hz' : ((univ : Finset V)ᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10) := by
    simp only [compl_univ,card_empty,Nat.cast_zero]
    positivity
  have hh := threshold99 H.min (closed_cutoff99 H.min (by norm_num : (0:ℝ) ≤ 1/2000) le_rfl)
  have hh' := hh.trans (le_self_pow₀ (by linarith only [H.min]) (by decide : 2 ≠ 0))
  obtain ⟨hw,hlo,hhi⟩ := tests106 E hκ hq hz hU hh' hz'
  have hp : palette104 d q := ⟨hq.many,hq.upper,Or.inl hq.off⟩
  have conn := (connected_of104 H (fibres_of104 E.1.prior.1 E.1.base) q hp).2
  exact Network.gap106 H hq.size
    (mul_le_mul_of_nonneg_right (by linarith only [hκ]) H.hℓ.le) conn hw hlo hhi

theorem accurate_high106 [Nonempty (Fin q)] (hlog : 100000 ≤ log (log d)) :
    G.accurate103 (Fin q) d (log d) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hq.data.hn)
  have hm := fast106 E hκ hq hz hlog
  let _ : Nonempty (G.State (Fin q)) := hm.1
  exact Network.accurate106_of_gap hq.data hq.size (by rw [Fintype.card_fin]; exact hq.many)
    (by rw [Fintype.card_fin]; exact hq.upper) hm (gap_high106 E hκ hq hz)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.gap_high106
#print axioms PaperB.Redraw93.accurate_high106
