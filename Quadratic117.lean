module
public import LocalRate117
public import Balls117
public import Reference117
public import PairMarginals117

@[expose] public section

/-! The one- and two-colouring local bounds. In particular the two-colouring estimate requires no exact balance, even on the individual colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

def mOne117 (q : ℕ) := (q:ℝ)*((q:ℝ)-1)
def mTwo117 (q : ℕ) := (q:ℝ)^2*((q:ℝ)-1)^2

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem params117 : 3 ≤ q ∧ q-1 ≤ d ∧ 0 < d ∧ 0 < mOne117 q ∧ 0 < mTwo117 q := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact ⟨hq,by omega,by omega,mul_pos H.qp hD,mul_pos (pow_pos H.qp _) (pow_pos hD _)⟩

theorem quadratic_one117 {Z : OneData114 d q} (hz : Z ∈ oneFeasible114 d q)
    (hb : Z ∈ oneBall117 d q (radius117 d (mOne117 q))) :
    onePhi114 Z.1 Z.2 ≤ Draw84.rate d q -
      mOne117 q/10 * energy117 oneN117 (mOne117 q) Z.1 Z.2 := by
  obtain ⟨hq,hd,hd',_,_⟩ := H.params117
  obtain ⟨W,hw,hu,he⟩ := one_reference117 hq hd
  have D := one_from_feasible114 hq hd hz
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hc : (Fintype.card (Fin q):ℝ) = q := by rw [Fintype.card_fin]
  have h := local_rate117 (M:=mOne117 q) hd' hc (one_degree117 hq) H.qp hD rfl hw
    (one_word_law114 hq hd) (fun a z h i => (one_mem117 _ _).mpr
      ((one_word_support114 a z h).1 i))
    (one_marginal117 hq hd) (one_second117 hq hd) H.witness_one117 D.centre D.law
    (fun a ha z hp => hu _ _ (D.support a ha z hp)) D.reversal hb
  have hc' := (joint117 D.centre (fun a ha => freq_law (D.law a ha) hd')).2
  rw [hc'] at h
  rw [←he]
  exact h

theorem quadratic_two117 {Z : Data114 d q} (hz : Z ∈ feasible114 d q)
    (hb : Z ∈ twoBall117 d q (radius117 d (mTwo117 q))) :
    phi Z.1 Z.2 ≤ 2*Draw84.rate d q -
      mTwo117 q/10 * energy117 twoN117 (mTwo117 q) (cell Z.1) Z.2 := by
  obtain ⟨hq,hd,hd',_,_⟩ := H.params117
  obtain ⟨W,hw,hu,he⟩ := two_reference117 hq hd
  have hx : Law (cell Z.1) := ⟨fun a => hz.1.1.1 a.1 a.2,hz.2.1⟩
  have hp (a) (ha : 0 < cell Z.1 a) : Law (Z.2 a) :=
    ⟨hz.1.1.2 a,mul_left_cancel₀ ha.ne' ((hz.2.2.1 a).trans (mul_one _).symm)⟩
  have hs (a) (ha : 0 < cell Z.1 a) (z) (hp' : 0 < Z.2 a z) : valid a z := by
    by_contra hn
    exact (mul_pos ha hp').ne' (hz.2.2.2.1 a z hn)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hc : (Fintype.card (Cell q):ℝ) = (q:ℝ)^2 := by simp [Cell,sq]
  have h := local_rate117 (M:=mTwo117 q) hd' hc (two_degree117 hq)
    (pow_pos H.qp _) (pow_pos hD _) rfl hw
    (product_law114 hq hd) (fun a z h i => (two_mem117 _ _).mpr
      ((product_support114 a z h).1 i))
    (pair_one117 hq hd) (pair_second117 hq hd) H.witness_two117 hx hp
    (fun a ha z hp' => hu _ _ (hs a ha z hp')) hz.2.2.2.2 hb
  rw [←he]
  exact h

end Scale

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.params117
#print axioms PaperB.Overlap107.Scale.quadratic_one117
#print axioms PaperB.Overlap107.Scale.quadratic_two117
