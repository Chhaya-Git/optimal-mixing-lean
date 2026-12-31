module
public import Main99
public import PathsBB50

@[expose] public section

/-! For off-band palettes, use the same small colouring as for the
transition. The target construction of checkpoint 99 handles the enlarged
pin budget. Only the route to that target needs the off-band activity test. -/
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : Network V} {d q h : ℕ} {U : Finset V}

theorem reserve104 {n : ℕ} {ℓ : ℝ} (H : RangeF50.Range n d q ℓ) :
    100*spare99 (comparison99 d ℓ) ≤ 72*q := by
  have hp : 0 < RangeF50.limit ℓ := by linarith only [limit99 H.data,H.data.min]
  have hc : comparison99 d ℓ ≤ q :=
    Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ H.hq).mp H.off))
  refine reserve99 H.data.min ((Nat.cast_le.mpr hc).trans ?_)
  exact le_mul_of_one_le_left H.hq.le
    (le_add_of_nonneg_right (div_nonneg (by norm_num) H.data.hℓ.le))

theorem exists104 (hg : ready99 d G)
    (H : RangeF50.Range (Fintype.card V) d q (log d)) :
    Nonempty (G.State (Fin q)) := by
  obtain ⟨s⟩ := hg.2.2.1
  have hreserve := reserve104 H
  obtain ⟨_,t,_,_⟩ := PathsBB50.of_colouring (C:=Fin q)
    (by rw [Fintype.card_fin,Fintype.card_fin]; omega) s
  exact ⟨t⟩

theorem connect104 (hg : ready99 d G)
    (H : RangeF50.Range (Fintype.card V) d q (log d))
    (ha : ActiveZ50.Active G (Fin q) (log d))
    (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (s a : G.State (Fin q)) (he : G.pin U s = G.pin U a) :
    ReflTransGen (G.move U) s a := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.data.hn)
  have H' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin q)) (log d) :=
    by simpa only [Fintype.card_fin] using H
  have hr := hg.2.2.2.1
  have hs := hg.1.2.2.2.2
  have P : HypBA50.Conditions G (Fin q) d (log d) :=
    ⟨H',hr,hs,hg.1.2.1,ha⟩
  have hlarge : log (d:ℝ) ≤ Fintype.card (Fin q) :=
    by linarith only [H'.large,H.data.hℓ]
  obtain ⟨A,t,hA,ht,hf⟩ := target99 hr hs H.data.log.symm H.data.min
    hlarge H'.ratio (reserve104 H') hg.2.2.1 hw hc (threshold99 H.data.min hk) s
  exact RouteBB50.join P hc hk (A:=A) (by omega) ht hf he

end PaperB.Clear97
#print axioms PaperB.Clear97.reserve104
#print axioms PaperB.Clear97.exists104
#print axioms PaperB.Clear97.connect104
