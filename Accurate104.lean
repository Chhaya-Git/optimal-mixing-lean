module
public import Setup104
public import Sign104

@[expose] public section

/-! The signed estimate on the full state space gives a relaxation
bound independent of the entropy coefficient. This extends
accurate_of_signed103 to all palettes in the specified off-band zone. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V} {d q N : ℕ} {K : ℝ}
    (E : Inputs104 G d N K) (hq : zone104 (Fintype.card V) d q K)

include E hq

theorem gap104 [Nonempty (G.State (Fin q))] :
    Flags.Secant.Walk.Accuracy.gap G.uniform (G.siteLaw (Fin q) (10000*log d)) (1/(2*10^10)) := by
  have H := hq.1.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have F := full104 E hq
  have spec : Centred45.residual G (exp (log d)) := by
    rw [H.log]; exact E.prior.1.1.2.2.2.2
  have hU : sparseClosed G.nb ⌊(1/2000)*log (d:ℝ)⌋₊ (univ : Finset V)ᶜ := by
    intro x _
    rw [compl_univ,inter_empty,card_empty]
    exact Nat.floor_pos.mpr (by linarith only [H.min])
  have hz : ((univ : Finset V)ᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10) := by
    simp only [compl_univ,card_empty,Nat.cast_zero]
    positivity
  have hh := threshold99 H.min (closed_cutoff99 H.min (by norm_num : (0:ℝ) ≤ 1/2000) le_rfl)
  have hh' := hh.trans (le_self_pow₀ (by linarith only [H.min]) (by decide : 2 ≠ 0))
  have hu : 0 < 10000*log (d:ℝ) := by linarith only [H.min]
  have hhi := WideCutoff102.lower F hU hh' (le_refl 10000)
    (fun i g => Cells51.crude (exp_pos _).le spec univ hu g)
  rw [Fintype.card_fin] at hhi
  obtain ⟨hw,hlo⟩ := signed104 E.prior.1 E.prior.2.1 E.prior.2.2.2.2 E.grid
    (bounds104 E hq) F (joint104 E hq) hq.1 E.size.giant E.extra
    (1/2000) (by norm_num) le_rfl univ hU hz
  have hp : palette104 d q := ⟨hq.1.many,hq.1.upper,Or.inl hq.1.off⟩
  have conn := (connected_of104 H (fibres_of104 E.prior.1 E.base) q hp).2
  refine Network.gap103 H hq.1.size conn hw ?_ hhi
  rw [Allowance50.cutoff,H.log]
  exact hlo

theorem accurate104 [Nonempty (Fin q)] (hm : G.fast103 (Fin q) d (log d)) :
    G.accurate103 (Fin q) d (log d) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hq.1.data.hn)
  let _ : Nonempty (G.State (Fin q)) := hm.1
  have hqd : q ≤ d := by
    have ht : 1 ≤ (d:ℝ)/q := (show 1 ≤ log (d:ℝ)/2 by
      linarith only [hq.1.data.hl]).trans hq.2.1
    exact Nat.cast_le (α:=ℝ) |>.mp (by simpa using (le_div_iff₀ hq.1.hq).mp ht)
  refine Network.accurate103_of_gap hq.1.data hq.1.size ?_ ?_ hm (gap104 E hq)
  · rw [Fintype.card_fin]; exact hq.1.many
  · rw [Fintype.card_fin]; exact hqd

end PaperB.Redraw93
#print axioms PaperB.Redraw93.gap104
#print axioms PaperB.Redraw93.accurate104
