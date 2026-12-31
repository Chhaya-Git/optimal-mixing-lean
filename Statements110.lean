module
public import Main106

@[expose] public section

/-! A direct statement of the rapid side in the authors' papers/B/front/results.tex
at 344dcc27bcdaede07e4a26392821ec6f71188a80. The local variance and entropy
use only the uniform draw from legal colours, including the current one.
All constants here are independent of the sampled graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Results110
open Finset Real Flags Flags.Secant Redraw93
set_option maxHeartbeats 2200000
variable {V : Type*} [Fintype V] {G : Network V} {q d : ℕ}

def Q (d q : ℕ) : Prop :=
  let ℓ := log (d:ℝ)
  let L := ℓ - 2*log ℓ + log 2
  let r := (d:ℝ)/q
  2 ≤ q ∧ q ≤ 2*d ∧ (r ≤ L-1/10 ∨ (|r-L| ≤ 1/10 ∧ Draw84.rate d q ≤ -1/(q:ℝ)))

theorem test_iff : Q d q ↔ palette104 d q := by
  unfold Q palette104 RangeF50.limit Penalty87.eligible
  dsimp only
  tauto

def coefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (12 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)

def LS (G : Network V) (d q : ℕ) : Prop :=
  ∀ f : G.State (Fin q) → ℝ, ent G.uniform (fun i => f i ^ 2) ≤
    coefficient d * ∑ x, ∑ i, G.uniform i * (f i - G.draw x f i)^2

def ET (G : Network V) (d q : ℕ) : Prop :=
  ∀ g : G.State (Fin q) → ℝ, (∀ i, 0 ≤ g i) → ent G.uniform g ≤
    coefficient d * ∑ x, ∑ i, G.uniform i *
      (G.draw x (fun j => plog (g j)) i - plog (G.draw x g i))

theorem both [Nonempty (Fin q)] (h : G.fast103 (Fin q) d (log d)) :
    LS G d q ∧ ET G d q := by
  obtain ⟨hne,L,hL,hb,hl,ht,_⟩ := h
  let _ : Nonempty (G.State (Fin q)) := hne
  constructor
  · intro f
    have hz := hl f
    simp only [entropy,Chain.localVariance,G.avg_draw] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right hb
      (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (G.uniform_pos i).le (sq_nonneg _)))
  · intro g hg
    have hz := ht g hg
    simp only [tot,Update.conditionalEnt,G.avg_draw] at hz
    have hnn := Chain.entropy_nonnegative G.uniform_pos G.uniform_sum hg
    exact hz.trans (mul_le_mul_of_nonneg_right hb
      (nonneg_of_mul_nonneg_right (hnn.trans hz) hL))

end PaperB.Results110
#print axioms PaperB.Results110.test_iff
#print axioms PaperB.Results110.both

