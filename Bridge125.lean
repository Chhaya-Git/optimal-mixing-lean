module
public import Space125
public import Conditioning125
public import Floor125
public import Scale125

@[expose] public section

/-! The remaining moment hypotheses and transfer of the lower tail from pairings to simple graphs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 340000

open Filter SlotsBF50 EdgeBL50
variable {d q n : ℕ} {ε : ℝ}


def pairLaw125 (d n : ℕ) := uniformWeight125 (space125 d n)

def data125 (d q : ℕ) (ε : ℝ) :=
  Tendsto (fun n => sq125 (pairLaw125 d n) (normalized125 d q ε n)) (evenSizes115 d)
      (nhds (full125 (means125 d) (biases125 d q))) ∧
  ∃ Y : ∀ n, space125 d n → ℕ → ℕ,
    (∀ᶠ n in evenSizes115 d, ∀ w, simple125 d n w → Y n w 0 = 0) ∧
    ordinary125 (evenSizes115 d) (pairLaw125 d) Y (means125 d) ∧
    weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε) Y
      (means125 d) (biases125 d q)


theorem arbitrary125 {V : Type} [Fintype V] {d m : ℕ} (hd : 0 < d)
    (hm : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (e : Deals V d m) (X : Equiv.Perm (V × Fin d) → ℝ) (P : Network V → Prop) (a : ℝ)
    (hr : ∀ σ, EdgeBL50.Simple (source (e.trans σ)) univ →
      P (GraphBM50.network (source (e.trans σ))) → X σ ≤ a)
    (f : Fintype (Equiv.Perm (V × Fin d))) :
    exp (-4*(d:ℝ)^2) * EnsembleY50.uniform d P ≤
      @bad125 _ f (@uniformWeight125 _ f) X (fun σ => EdgeBL50.Simple (source (e.trans σ)) univ) a := by
  convert conditioning125 hd hm hn e X P a hr using 2
  all_goals congr 2
  all_goals exact Subsingleton.elim _ _

theorem lower_bridge125 (hd : 0 < d) (h : Even (n*d)) (hn : 4*(d+1) ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * moment118 (deal125 h) q ε 1) :
    exp (-4*(d:ℝ)^2) * EnsembleY50.uniform d
      (fun G : Network (Fin n) => exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ a*b) ≤
    bad125 (pairLaw125 d n) (normalized125 d q ε n) (simple125 d n) b := by
  have hi : simple125 d n = fun σ => Simple (source ((deal125 h).trans σ)) univ := by
    funext σ
    simp only [simple125,dite_eq_left h]
  rw [hi]
  unfold pairLaw125
  refine arbitrary125 hd (size125 h) (by simpa only [Fintype.card_fin] using hn)
    (deal125 h) (normalized125 d q ε n)
    (fun G : Network (Fin n) => exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ a*b) b ?_ (inferInstance : Fintype (space125 d n))
  intro σ hs hp
  rw [normalized125,dite_eq_left h]
  apply normalized_le125 (deal125 h) σ ha hf hb
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos (-((n:ℝ)*Draw84.rate d q))).le) hp
  have hx := clean_eq124 (deal125 h) σ q ε hs
  rw [cleanCount124,ite_eq_left hs] at hx
  rw [hx]
  apply sub_nonneg.mp
  rw [yz115]
  positivity

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lower_bridge125
