module
public import RowsBV50

@[expose] public section

/-! A fixed multiset of labels distributed uniformly among outside stubs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace PermutationBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open RowBV50 ModeBE50 HistBE50

def dist (h : V × Fin d → I) := empirical (freq h) (Fintype.card (V × Fin d))

def mean (a : I → ℝ) (h : V × Fin d → I) := TiltBO50.E (dist h) a

def exceeds (a : I → ℝ) (L B : ℝ) (h : V × Fin d → I) :=
  B < RowsBV50.total L (mean a h) a h

def fails (a : I → ℝ) (L B : ℝ) (h : V × Fin d → I) :=
  (univ : Finset (Equiv.Perm (V × Fin d))).filter
    (fun e : Equiv.Perm (V × Fin d) => exceeds a L B (h ∘ e))

lemma fraction (a : I → ℝ) (L B : ℝ) (h : V × Fin d → I) :
    fails a L B h =
      ProjectBE50.hits _ h (fun w => B < RowsBV50.total L (mean a h) a w) := by
  refine SwapBO50.filters ?_
  intro e
  simp only [exceeds,mean,dist,HistBE50.perm]

lemma moments (a : I → ℝ) (h : V × Fin d → I) :
    second (dist h) a = energy (a ∘ h)/Fintype.card (V × Fin d) :=
  FormBO50.average (fun i => a i^2) h

theorem probability (hd : 0 < d) (hn : 0 < Fintype.card V)
    (ht : ∀ i, |t/√(d:ℝ)*a i| ≤ 1/100) (hp : 0 ≤ t) (hL : 4*t*L ≤ 1/1000)
    (h : V × Fin d → I) (hv : t^2*second (dist h) a ≤ 1/100) (B : ℝ) :
    ((fails a L B h).card:ℝ)/Fintype.card (Equiv.Perm (V × Fin d)) ≤
      exp (price I (Fintype.card (V × Fin d)) +
        t^2*(11/10*Fintype.card V*second (dist h) a-B)) := by
  have hn' : 0 < Fintype.card (V × Fin d) := by
    rw [Fintype.card_prod,Fintype.card_fin]; positivity
  have he := SampleBE50.upper h (fun w => B < RowsBV50.total L (mean a h) a w)
    (Equiv.refl _) hn'
  rw [fraction,Fintype.card_perm]
  refine he.trans ?_
  rw [exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hf := RowsBV50.tail (V:=V) (ModeBE50.law (HistBE50.total h) hn') hd ht hp hL hv B
  refine le_trans ?_ hf
  exact (sum_congr (SwapBO50.filters (fun _ => Iff.rfl)) (fun _ _ => rfl)).le

end PermutationBV50
#print axioms PermutationBV50.probability
