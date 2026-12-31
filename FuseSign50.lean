module
public import Fuse50

@[expose] public section
/-! The local star estimates imply the signed estimate on each
normalised low-energy test. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace FuseSign50
open PaperB Pins50 Moment50 Transport50
variable {V C : Type*} [Fintype V] [Fintype C]

def Stars (G : Network V) (U : Finset V) (R T ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  Rates49.energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    Fuse50.Required g (κ*ℓ) R T ℓ c α δ (Lift52.price ℓ κ) (weights G U (Fintype.card C) ℓ)

theorem target {G : Network V} {U : Finset V} {R P ℓ W₀ T K κ c α δ B₀ p₀ : ℝ} {h p k₀ k N : ℕ}
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (D : RegularB50.geometry G ℓ p) (hu : Uᶜ.card ≤ p)
    (hU : sparseClosed G.nb h Uᶜ) (hhℓ : (h:ℝ) ≤ ℓ^2)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (spec : Centred45.residual G (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hw : 1/ℓ ≤ W₀) (hw' : W₀ ≤ 1/16) (hT : 1 ≤ T) (ht' : T ≤ ℓ)
    (cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (classes : ObserveU50.Classes G ℓ) (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (hd : 0 < δ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (i : G.State C) (f : G.State C → ℝ)
    (grid : GridD50.params ℓ B₀ k N) (hp : AtomBudget50.cap (6*B₀+1) ≤ P)
    (grids : ApplyD50.grids (Pins50.free G U) (Pins50.lists G U i) ℓ B₀ k N)
    (fixed : FixedD50.all (Pins50.free G U) (Pins50.lists G U i) ℓ p₀ k₀ k)
    (p : Stars G U R T ℓ κ c α δ i f) : ExposureGraph50.Signed G U ℓ κ c α δ i f := by
  intro e d
  have sg := p e d
  let g := pull U i f
  have H := Pins50.frame G U i F hU hhℓ
  have hi : Column50.Induced (Pins50.free G U) G := Column50.induced G Uᶜ
  have M : BulkB50.Hyp (Pins50.free G U) G (Pins50.lists G U i) P R ℓ W₀ T K :=
    ⟨H,hn,hP,hr,hcap,hi,classes,spec,hw,hw',hT,ht',cover⟩
  have h₂ : Forms50.second (κ*ℓ) g ≤ δ/2 * Rates49.energy (κ*ℓ) g :=
    le_trans d (by rw [show Rates49.energy (κ*ℓ) g = _ from e]; exact le_of_eq (by ring))
  have he := h₂.trans (mul_le_mul_of_nonneg_right (by linarith : δ/2 ≤ δ)
    (Graph49.energy_nn _ _))
  have h₁ := Fuse50.budget g M grid grids fixed hp (Pins50.bans G U i hU hhℓ (by linarith [F.min]))
    (PinnedB50.marked D U hu i)
    (fun x => (Nat.cast_le.mpr (Finset.card_le_card (hi.1 x))).trans (D.deg x))
    hκ hk hδ he sg
  have hc := Cells51.crude (exp_pos _).le spec U
    (show 0 < κ*ℓ from mul_pos (by linarith) (by linarith [F.min])) g
  exact Lift52.sign g (Bound50.actual H (Pins50.sub G U)).nn
      (Bound50.square H hκ (Bound50.one _) g) h₂
      (by unfold Lift52.price; linarith only [hc]) h₁

end FuseSign50
#print axioms FuseSign50.target
