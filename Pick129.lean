module
public import Walk129

@[expose] public section

/-! A closed set of more than twice v ports contains v+1 distinct pairs.
Delete both ports of a chosen pair to retain closure at the next step. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

theorem pick129 {I : Type} {p : I → I} (hp : Function.Involutive p)
    (hn : ∀ z, p z ≠ z) (s : Finset I) (hc : ∀ z ∈ s, p z ∈ s)
    {v : ℕ} (hs : 2*v < s.card) :
    ∃ t : Fin (v+1) × Bool ↪ I, ∀ i, t (i,true) ∈ s ∧ p (t (i,true)) = t (i,false) := by
  have hinj (z : I) : Function.Injective (fun b : Bool => if b then z else p z) := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (hn z h).elim
    · exact (hn z h.symm).elim
    · rfl
  induction v generalizing s with
  | zero =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨⟨fun a => if a.2 then z else p z,fun _ _ h =>
      Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) (hinj z h)⟩,fun _ => ⟨hz,rfl⟩⟩
  | succ v ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by omega)
    let S := (s.erase z).erase (p z)
    have hm (w : I) : w ∈ S ↔ w ≠ p z ∧ w ≠ z ∧ w ∈ s := by simp only [S,mem_erase]
    have hc' : ∀ w ∈ S, p w ∈ S := by
      intro w hw
      obtain ⟨h₁,h₂,h₃⟩ := (hm w).mp hw
      exact (hm _).mpr ⟨fun h => h₂ (hp.injective h),
        fun h => h₁ ((hp w).symm.trans (congrArg p h)),hc w h₃⟩
    have hs' : 2*v < S.card := by
      rw [show S = (s.erase z).erase (p z) from rfl,
        card_erase_of_mem (mem_erase.mpr ⟨hn z,hc z hz⟩),card_erase_of_mem hz]
      omega
    obtain ⟨t,ht⟩ := ih S hc' hs'
    have hsep (i : Fin (v+1)) (b c : Bool) : t (i,b) ≠ (if c then z else p z) := by
      have ht' : t (i,b) ∈ S := by
        cases b
        · rw [←(ht i).2]
          exact hc' _ (ht i).1
        exact (ht i).1
      cases c
      · exact ((hm _).mp ht').1
      exact ((hm _).mp ht').2.1
    let f : Fin (v+1+1) → Bool → I :=
      Fin.cons (fun b => if b then z else p z) (fun i b => t (i,b))
    have hf : Function.Injective (fun a : Fin (v+1+1) × Bool => f a.1 a.2) := by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      change f i b = f j c at h
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [f,Fin.cons_zero,Fin.cons_succ] at h
      · exact Prod.ext rfl (hinj z h)
      · exact (hsep _ c b h.symm).elim
      · exact (hsep _ b c h).elim
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (t.injective h)
      rfl
    refine ⟨⟨_,hf⟩,?_⟩
    intro i
    change f i true ∈ s ∧ p (f i true) = f i false
    cases i using Fin.cases with
    | zero => exact ⟨hz,rfl⟩
    | succ i =>
      simp only [f,Fin.cons_succ]
      exact ⟨((hm _).mp (ht i).1).2.2,(ht i).2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pick129
