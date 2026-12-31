module
public import SimpleBM50

@[expose] public section

/-! One simplicity step when a prescribed set of slot switches preserves
the family under consideration. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50 MoveBL50 HistBE50
set_option maxHeartbeats 1500000

theorem restricted124 {V : Type} [Fintype V] {d m : ℕ} {W : Finset (Slots m → V)}
    {i : Fin m} {S : Finset (Fin m)} {T : Finset (Slots m)}
    (hi : i ∉ S) (hw : ∀ w ∈ W, freq w = fun _ => d)
    (hk : ∀ w ∈ W, ∀ t ∈ T, move w i t ∈ W) :
    (W.filter (fun w => Simple w S)).card * (T.card - 2*(d+1)*d) ≤
      (W.filter (fun w => Simple w (insert i S))).card * T.card := by
  let A := (W.filter fun w => Simple w S).sigma (fun w => T ∩ SafeBL50.safe w i)
  have hlo : (W.filter (fun w => Simple w S)).card * (T.card - 2*(d+1)*d) ≤ A.card := by
    unfold A
    rw [card_sigma,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun w h => ?_
    have hc := SafeBL50.count (hw w (mem_filter.mp h).1) i
    have hu := card_le_univ (T ∪ SafeBL50.safe w i)
    rw [slots] at hu
    have he := card_union_add_card_inter T (SafeBL50.safe w i)
    omega
  let F := fun p : (Σ _ : Slots m → V, Slots m) => (move p.1 i p.2,p.2)
  have hf : Function.Injective F := by
    rintro ⟨w,t⟩ ⟨b,s⟩ he
    obtain ⟨h,rfl⟩ := Prod.mk.inj he
    exact congrArg (fun g => Sigma.mk g t)
      ((twice w i t).symm.trans ((congrArg (fun g => move g i t) h).trans (twice b i t)))
  refine hlo.trans ?_
  rw [←card_product]
  refine card_le_card_of_injOn F ?_ hf.injOn
  rintro ⟨w,t⟩ h
  obtain ⟨ha,hb⟩ := mem_sigma.mp h
  obtain ⟨hw',hs⟩ := mem_filter.mp ha
  obtain ⟨ht,hsafe⟩ := mem_inter.mp hb
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hk w hw' t ht,
    SimpleBL50.after (mem_filter.mp hsafe).2 hs hi⟩,ht⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.restricted124
