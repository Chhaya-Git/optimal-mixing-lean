module
public import Project124
public import GraphTransfer115

@[expose] public section

/-! Transfer the simplicity estimate to permutations of a fixed deal.
The required minimum class size follows from balance alone. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50
set_option maxHeartbeats 1600000

theorem large_of124 {V : Type} [Fintype V] [Nonempty V] {q : ℕ} {ε : ℝ}
    {c : V → Fin q} (hq : 0 < q) (he : ε ≤ 1/(2*(q:ℝ)))
    (hc : ∀ b, |emp115 c b - 1/(q:ℝ)| < ε) : large124 c := by
  intro b
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hlo : 1/(2*(q:ℝ)) ≤ emp115 c b := by
    linarith only [(abs_lt.mp (hc b)).1,he,show 1/(q:ℝ) = 2*(1/(2*q)) by field_simp]
  rw [emp115,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hlo
  have heq : hist115 c b = (univ.filter fun v => c v = b).card := by
    unfold hist115
    congr 1
    ext
    simp
  rw [heq] at hlo
  exact_mod_cast hlo

theorem perm124 {V : Type} [Fintype V] [Nonempty V] {q d m : ℕ}
    {c : V → Fin q} (e : Deals V d m) (hq : 0 < q)
    (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (h : large124 c) :
    (∑ σ : Equiv.Perm (V × Fin d),
      if valid124 c (source (e.trans σ)) then (1:ℝ) else 0) * simpleCost124 d q ≤
    (∑ σ : Equiv.Perm (V × Fin d), if valid124 c (source (e.trans σ)) ∧
      EdgeBL50.Simple (source (e.trans σ)) univ then (1:ℝ) else 0) := by
  have hu := deals124 hq hm hbig h
  have hp : 0 < (Fintype.card (Deals V d m):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
  rw [prob,prob,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp,
    ←sum_boole,←sum_boole,←Equiv.sum_comp (permDeals115 e),
    ←Equiv.sum_comp (permDeals115 e)] at hu
  refine hu.trans_eq (sum_congr rfl fun σ _ => ?_)
  by_cases hs : valid124 c (source (e.trans σ)) ∧ EdgeBL50.Simple (source (e.trans σ)) univ
  · rw [ite_eq_left hs]
    exact ite_eq_left hs
  rw [ite_eq_right hs]
  exact ite_eq_right hs

end PaperB.Overlap107
#print axioms PaperB.Overlap107.large_of124
#print axioms PaperB.Overlap107.perm124
