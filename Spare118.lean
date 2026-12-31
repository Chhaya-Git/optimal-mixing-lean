module
public import Third118
public import Types114

@[expose] public section

/-! A covering tail occupies d−1 positions. The first letter can then
be changed arbitrarily among compatible letters, simultaneously in
both coordinates of a pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

def spare118 {C : Type} (d : ℕ) (N : C → Finset C) (E : C → (Fin d → C) → Prop) :=
  ∀ a b c, b ∈ N a → c ∈ N a → ∃ (z w : Fin d → C) (i : Fin d),
    E a z ∧ E a w ∧ z i = b ∧ w i = c ∧ ∀ j, j ≠ i → z j = w j

private theorem tail118 {n q : ℕ} (hq : 3 ≤ q) (hn : q ≤ n+1) (a : Fin q) :
    ∃ z : Fin n → Fin q, validOne114 a z := by
  have hp : 0 < q-1 := by omega
  let e : {j : Fin q // j ≠ a} ≃ Fin (q-1) := Fintype.equivOfCardEq (by
    have he : univ.filter (fun j : Fin q => j ≠ a) = univ.erase a := by ext; simp
    rw [Fintype.card_subtype,he,card_erase_of_mem (mem_univ a),card_univ,
      Fintype.card_fin,Fintype.card_fin])
  let g (i : Fin n) : Fin (q-1) := ⟨i.val % (q-1),Nat.mod_lt _ hp⟩
  have hg : Function.Surjective g := by
    intro j
    exact ⟨⟨j.val,by omega⟩,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  refine ⟨fun i => (e.symm (g i)).1,fun i => (e.symm (g i)).2,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := hg (e ⟨j,hj⟩)
  exact ⟨i,by simp [hi]⟩

private theorem spare_of_tail118 {n : ℕ} {C : Type} {N : C → Finset C}
    {E : C → (Fin (n+1) → C) → Prop}
    (h : ∀ a, ∃ z : Fin n → C, ∀ b ∈ N a, E a (Fin.cons b z)) :
    spare118 (n+1) N E := by
  intro a b c hb hc
  obtain ⟨z,hz⟩ := h a
  refine ⟨Fin.cons b z,Fin.cons c z,0,hz b hb,hz c hc,rfl,rfl,?_⟩
  intro j hj
  cases j using Fin.cases
  · exact (hj rfl).elim
  simp

theorem one_spare118 {d q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    spare118 d (@oneN117 q) validOne114 := by
  cases d with
  | zero => omega
  | succ n =>
    apply spare_of_tail118
    intro a
    obtain ⟨z,hz⟩ := tail118 hq hd a
    refine ⟨z,fun b hb => ⟨?_,?_⟩⟩
    · intro i
      cases i using Fin.cases
      · exact (one_mem117 a b).mp hb
      exact hz.1 _
    intro j hj
    obtain ⟨i,hi⟩ := hz.2 j hj
    exact ⟨i.succ,by simpa using hi⟩

theorem two_spare118 {d q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    spare118 d (@twoN117 q) valid := by
  cases d with
  | zero => omega
  | succ n =>
    apply spare_of_tail118
    intro a
    obtain ⟨z,hz⟩ := tail118 hq hd a.1
    obtain ⟨w,hw⟩ := tail118 hq hd a.2
    refine ⟨fun i => (z i,w i),fun b hb => ⟨?_,?_,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (two_mem117 a b).mp hb
      | succ k => exact ⟨hz.1 k,hw.1 k⟩
    · intro j hj
      obtain ⟨i,hi⟩ := hz.2 j hj
      exact ⟨i.succ,by simpa using hi⟩
    intro j hj
    obtain ⟨i,hi⟩ := hw.2 j hj
    exact ⟨i.succ,by simpa using hi⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_spare118
#print axioms PaperB.Overlap107.two_spare118
