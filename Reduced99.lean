module
public import Shrink99
public import Compare99
public import Transport99

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset
set_option maxHeartbeats 1000000

/-- Once the active fraction has fallen by C₀/ℓ, the common comparison
event applies at the current palette size. Clear a specified colour. -/
theorem reduced99 {V : Type*} [Fintype V] [Nonempty V] {G : Network V}
    {S : Finset V} {d q j h : ℕ} {ℓ C₀ : ℝ}
    (H : ScopeH50.Data (Fintype.card V) d ℓ) (hn : (d:ℝ)^6 ≤ Fintype.card V)
    (hr : ∀ x, (G.nb x).card = d) (hc : Centred45.residual G d)
    (ht : SparseM50.small 4 (1/(d:ℝ)^3) G)
    (hg : ActiveZ50.Active G (Fin (comparison99 d ℓ)) ℓ) (hC : 100 ≤ C₀)
    (hq : Penalty87.eligible d ℓ q) (hj : j < Penalty87.deletionLimit q)
    (hlo : (S.card:ℝ)/Fintype.card V ≤ 1-C₀/ℓ)
    (hhi : (S.card:ℝ)/Fintype.card V ≤ 1-(j:ℝ)/Penalty87.deletionLimit q)
    (s : V → Option (Fin (q-j))) (A : V → Finset (Option (Fin (q-j))))
    (i : Fin (q-j)) (hs : Redraw93.Admissible G none A s)
    (hlive : ∀ x ∈ S, s x ≠ none) (ha : ∀ x ∈ S, A x = univ)
    (hk : h+4 ≤ RangeF50.threshold ℓ)
    (hper : ∀ x ∈ S, (personal98 G none s S x).card ≤ h) :
    ∃ v, Redraw93.Reach G none A s v ∧ (∀ x ∈ S, v x ≠ some i) ∧
      (∀ x ∉ S, v x = s x) := by
  obtain ⟨hql,hqQ,hQ,load⟩ := compare99 H hq
  obtain ⟨hsh,hp⟩ := shrink99 H.hn H.min hC hql load hQ hj hlo hhi
  have hh : (h:ℝ) ≤ ℓ := by
    have hsiz : h ≤ RangeF50.threshold ℓ := by omega
    have hfloor : (RangeF50.threshold ℓ:ℝ) ≤ ℓ/1000 :=
      Nat.floor_le (div_nonneg H.hℓ.le (by norm_num))
    exact (Nat.cast_le.mpr hsiz).trans (hfloor.trans (by linarith only [H.hℓ]))
  have hf := transport99 hg (range99 H hn).colors ((Nat.sub_le q j).trans hqQ)
    hk H.min hsh
  obtain ⟨v,hv,_,he,hoff⟩ := batch_stage98 hr hc ht H.log.symm H.min hn hp
    s A i hs hlive ha hh hper hf ∅ (empty_subset S) (by simp) (by simp)
  exact ⟨v,hv,by simpa using he,hoff⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.reduced99
