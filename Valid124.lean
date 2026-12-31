module
public import Project124
public import GraphValid115
public import SquareMomentBase118

@[expose] public section

/-! A port and its slot have the same opposite colour for arbitrary deals.
No simplicity condition is needed for validity or balance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50
set_option maxHeartbeats 1200000

theorem valid_iff124 {V : Type} [Fintype V] {d q m : ℕ}
    (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (c : V → Fin q) :
    valid124 c (source (e.trans σ)) ↔
      ∀ v, validOne114 (decorate115 e σ c v).1 (decorate115 e σ c v).2 := by
  have witness (v : V) (b : Fin q) :
      (∃ s, source (e.trans σ) s = v ∧ c (source (e.trans σ) (mate s)) = b) ↔
        ∃ i, (decorate115 e σ c v).2 i = b := by
    constructor
    · rintro ⟨s,hs,he⟩
      have h : (v,(e.trans σ s).2) = e.trans σ s := Prod.ext hs.symm rfl
      refine ⟨(e.trans σ s).2,?_⟩
      change c (mate115 e σ (v,(e.trans σ s).2)).1 = b
      rw [h]
      change c (source (e.trans σ) (mate ((e.trans σ).symm (e.trans σ s)))) = b
      rw [Equiv.symm_apply_apply]
      exact he
    rintro ⟨i,hi⟩
    exact ⟨(e.trans σ).symm (v,i),by simp [source],hi⟩
  constructor
  · rintro ⟨hp,hc⟩ v
    refine ⟨?_, fun b hb => (witness v b).mp (hc v b hb)⟩
    intro i hi
    obtain ⟨⟨j,u⟩,hs,he⟩ := (witness v (c v)).mpr ⟨i,hi⟩
    rw [←hs] at he
    cases u
    · exact hp j he.symm
    exact hp j he
  intro h
  refine ⟨?_, fun v b hb => (witness v b).mpr ((h v).2 b hb)⟩
  intro j he
  let v := source (e.trans σ) (j,true)
  obtain ⟨i,hi⟩ := (witness v (c v)).mp ⟨(j,true),rfl,he⟩
  exact (h v).1 i hi

theorem member124 {V : Type} [Fintype V] {d q m : ℕ}
    (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (c : V → Fin q) (ε : ℝ) :
    decorate115 e σ c ∈ singleSet115 V d q (balancedOne118 d q ε) ↔
      valid124 c (source (e.trans σ)) ∧ ∀ b, |emp115 c b - 1/(q:ℝ)| < ε := by
  rw [valid_iff124,singleSet115,mem_filter,and_iff_right (mem_univ _)]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.valid_iff124
#print axioms PaperB.Overlap107.member124
