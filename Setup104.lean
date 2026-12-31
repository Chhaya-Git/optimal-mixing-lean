module
public import Connect104
public import Coarse104
public import Pinned104
public import Cover104
public import FixedFamily104
public import Grid104
public import ExtraCost104

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive AtomBudget50
structure Size104 (d : ℕ) (K : ℝ) : Prop where
  large : Large101_wide (log d)
  lower : 1 ≤ K
  localBound : 10^10*(3*WideFrame99.B*K)^2 ≤ log d
  cover : ChooseH50.cap K radius101_wide ≤ log d
  start : price104 ≤ log (log d)
  dyadic : price100 ≤ log (log d)
  coarse : 2*cap reciprocal100_wide ≤ log d
  giant : Explicit72.Giant (scale104 K) (log d)

structure Inputs104 (G : Network V) (d N : ℕ) (K : ℝ) : Prop where
  prior : ready101_wide d G
  size : Size104 d K
  order : (d:ℝ)^6*log d ≤ Fintype.card V
  grid : GridD50.params (log d) price100 (cutoff100 (log d)) N
  base : base104 d G
  first : allFixed104 G d
  tests : allGrid104 G d N
  covers : allCover104 G d K
  extra : extra104 G K (log d)
  sparse : SparseM50.small (2*ChoicesM50.threshold (log d)) (Density103.fraction d (log d)) G

variable (E : Inputs104 G d N K) (hq : zone104 (Fintype.card V) d q K)
include E hq

theorem bounds104 :
    BoundsE50.Bounds G (Fin q) (99/100) (log d) price100 (limit100 (Fintype.card V) d (log d))
      (RangeF50.threshold (log d)) (cutoff100 (log d)) N := by
  have S := fixed_schedule104 hq.1 E.order hq.2.1 E.size.start E.size.dyadic E.grid
  exact ⟨S.margin,S.order,S.lower,by rw [Fintype.card_fin];exact S.palette,
    (E.base q hq.1).2,E.first q hq.1 hq.2.1,E.tests q hq.1 hq.2.1⟩

theorem full104 :
    WideFrame99.Frame G (fun _ => (univ : Finset (Fin q))) (log d) K := by
  refine frame104 E.prior.1.2.2.2.1 E.prior.2.1 E.size.large.local₁ E.size.localBound
    ?_ E.size.lower ?_
  · rw [Fintype.card_fin]; exact hq.1
  rw [Fintype.card_fin]; exact hq.2.2

theorem joint104 {A : Network V} {L : V → Finset (Fin q)}
    (h : Column50.Induced A G)
    (hf : WideFrame99.Frame A L (log d) K) :
    WideJoint101.Hyp A G L reciprocal100_wide radius101_wide (log d)
      (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide) K ∧
      Column50.Cut G (Fintype.card (Fin q)) radius101_wide (log d) := by
  have H := E.prior.1.2.2.2.2.1
  obtain ⟨D,hlo⟩ := band104 hq E.size.lower E.size.cover
  have hb : Centred45.residual G (exp (log d)) := by
    rw [H.log]
    exact E.prior.1.1.2.2.2.2
  have hs : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact E.prior.1.2.2.2.2.2
  refine ⟨⟨hf,hs,rank101_wide,le_rfl,E.size.large.upper,h,E.prior.1.1.2.2.2.1,hb,hlo,D.wn,?_,D.narrow,?_⟩,?_⟩
  · linarith only [D.big]
  · rw [Fintype.card_fin]
    exact E.covers q hq
  rw [Fintype.card_fin]
  exact cut104 hq radius_ge101_wide E.size.large.cut₁ E.size.large.cut₂ E.prior.2.2.2.2


end PaperB.Redraw93
#print axioms PaperB.Redraw93.bounds104
#print axioms PaperB.Redraw93.full104
#print axioms PaperB.Redraw93.joint104
