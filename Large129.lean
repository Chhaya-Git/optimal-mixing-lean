module
public import Union129
public import Pick129

@[expose] public section

/-! Distinct intersecting cycles prescribe at least one more pair than their number of vertices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {B : Type} [Fintype B] {j : B → ℕ} {d n v : ℕ}
variable {p : Fin n × Fin d → Fin n × Fin d} {x : system128 (pos129 j) (Fin n) d}

theorem large129 (hp : Function.Involutive p) (hx : fit129 j p x)
    (hn : ¬ distinct129 x) : 2*(sites128 x).card < (used129 j x).card := by
  rw [← image129]
  by_contra h
  apply hn
  rintro ⟨b,i⟩ ⟨c,l⟩ he
  by_cases hbc : b = c
  · subst c
    have hil : i = l := (hx.1 b).1.1 he
    rw [hil]
  have hs := slice129 hp (hx.1 b) (hx.1 c) (hx.2.ne hbc) (i := i) (l := l) he
    (used129 j x) (inside129 x b) (inside129 x c)
  have heq : (fun a b : Fin n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [heq] at hs
  apply False.elim
  apply h
  apply hs
  intro a ha
  convert two_ports129 hx a ha using 3

theorem prescribe129 (hp : Function.Involutive p) (hfp : ∀ z, p z ≠ z)
    (hx : fit129 j p x) (hn : ¬ distinct129 x) (hv : (sites128 x).card = v) :
    ∃ t : Fin (v+1) × Bool ↪ Fin n × Fin d,
      ∀ q : Fin n × Fin d → Fin n × Fin d, Function.Involutive q →
      fit129 j q x → ∀ i, q (t (i,true)) = t (i,false) := by
  have hc : ∀ z ∈ used129 j x, p z ∈ used129 j x := by
    intro z hz
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hz
    exact inside129 x b (stable129 hp (hx.1 b) hb)
  have hs := large129 hp hx hn
  rw [hv] at hs
  obtain ⟨t,ht⟩ := pick129 hp hfp _ hc hs
  refine ⟨t,fun q hq hy i => ?_⟩
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp (ht i).1
  exact (same_mate129 hq hp (hy.1 b) (hx.1 b) hb).trans (ht i).2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.large129
#print axioms PaperB.Overlap107.prescribe129
