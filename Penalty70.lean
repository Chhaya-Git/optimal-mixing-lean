module
public import Tangent70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


open ExchangeZ50 EnsembleY50 SliceY50

def priceCut (n d : ℕ) (L ε k p : ℝ) :=
  (1-ε)*((d:ℝ)/n)*((1-2*L)*(L*(k*p-p)))

theorem contract [Nonempty V] (hd : 0 < d) (htk : 0 < k) (hk : T.card = k)
    (hp : S.card = p) (hl : 0 ≤ L) (hm : 2*L ≤ 1)
    (he : 1/(d:ℝ) + (2*((k:ℝ)+p)+3*d+4)/Fintype.card V ≤ ε) (hε : ε ≤ 1) :
    ∑ G ∈ ensemble V d, ∏ x ∈ S, response G L T x ≤
      exp (-priceCut (Fintype.card V) d L ε k p) * (ensemble V d).card := by
  have hn := Fintype.card_pos (α:=V)
  have hs := support hl T S
  have ha : ((T ∪ S).card:ℝ) ≤ (k:ℝ)+p := by
    have h := card_union_le T S
    rw [hk,hp] at h;exact_mod_cast h
  have hb : 1/(d:ℝ) + (2*((T ∪ S).card:ℝ)+3*d+4)/Fintype.card V ≤ ε := by
    refine le_trans ?_ he
    gcongr
  have ht := PartitionZ50.complete hs hn hd
  rw [neg_mul] at ht
  rw [EnsembleY50.card]
  refine le_trans (le_of_eq ?_) (ht.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)))
  · unfold ensemble
    rw [sum_image (EnsembleY50.injective V d)]
    refine sum_congr rfl fun D hD => ?_
    rw [value (SliceY50.mem.mp hD).1,CutsC50.edges,mul_sum,Real.exp_sum]
    rfl
  unfold priceCut
  rw [←hk,←hp]
  exact mul_le_mul (RateZ50.lower hn hd hb hε) (loss hl hm T S)
    (by
      have h : (1:ℝ) ≤ T.card := by exact_mod_cast (hk.symm ▸ htk : 1 ≤ T.card)
      exact mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hl
        (sub_nonneg.mpr (le_mul_of_one_le_left (Nat.cast_nonneg _) h))))
    (by unfold rate; positivity)

#print axioms contract

end Moment70
