module
public import Setup104
public import Tails104

@[expose] public section

/-! The empirical input for each successive ban follows from the same
tests as the marked estimates. This gives the marginal bound simultaneously
for all off-band palettes in zone104 and all admissible prescriptions. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {d q h N : ℕ}
    {K : ℝ} {U : Finset V} {x : V}

theorem tails104 (E : Inputs104 G d N K) (hq : zone104 (Fintype.card V) d q K)
    (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (hx : x ∈ U) : tails99_wide G U x (Fin q) (log d) := by
  intro i Y hY
  have hh : (h:ℝ) ≤ (log d)^2 :=
    (threshold99 E.size.large.min hk).trans
      (le_self_pow₀ (by linarith only [E.size.large.min]) (by decide))
  have he : (insert x Uᶜ).erase x = Uᶜ := erase_insert (notMem_compl.mpr hx)
  exact empirical104 E.prior.1 E.prior.2.1 E.grid (bounds104 E hq) (full104 E hq)
    E.size.coarse (joint104 E hq) hh (insert x Uᶜ) x (he.symm ▸ hc) (he.symm ▸ hw) i Y hY

def marginals104 (d : ℕ) (K : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, zone104 (Fintype.card V) d q K → ∀ α : ℝ, 0 < α → α ≤ 1/2000 →
    ∀ U : Finset V, sparseClosed G.nb ⌊α*ℓ⌋₊ Uᶜ →
      (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10) →
      ∀ (s : G.State (Fin q)) (x : V), x ∈ U → ∀ i : Fin q,
        (∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y) →
        0 < ((G.fixed Uᶜ s).card:ℝ) ∧ (1/2:ℝ)^d / q ≤
          (((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card:ℝ) / (G.fixed Uᶜ s).card

theorem marginals_of104 (E : Inputs104 G d N K) : marginals104 d K G := by
  intro q hq α ha hb U hc hw s x hx i hi
  have hk := closed_cutoff99 E.size.large.min ha.le hb
  have hq' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin q)) (log d) := by
    rw [Fintype.card_fin]
    exact hq.1
  have ht := marginal_of_tails104 E.prior.1 hq' (E.base q hq.1).1 (full104 E hq)
    hc hk hw s x hx i hi (tails104 E hq hc hk hw hx)
  rw [Fintype.card_fin] at ht
  refine ⟨ht.1,ht.2.trans (le_of_eq ?_)⟩
  congr 3
  ext a
  simp

end PaperB.Redraw93
#print axioms PaperB.Redraw93.tails104
#print axioms PaperB.Redraw93.marginals_of104
