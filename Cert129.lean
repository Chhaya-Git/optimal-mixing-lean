module
public import Large129
public import Split129

@[expose] public section

/-! Choose the pairs for each possible overlapping system before sampling a pairing. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {B : Type} [Fintype B] {j : B → ℕ} {d n v : ℕ}
variable {p : Fin n × Fin d → Fin n × Fin d} {x : system128 (pos129 j) (Fin n) d}

def candidates129 (j : B → ℕ) (d v n : ℕ) :=
  univ.filter fun x : system128 (pos129 j) (Fin n) d =>
    (sites128 x).card = v ∧ ¬ distinct129 x ∧
    ∃ p, Function.Involutive p ∧ (∀ z, p z ≠ z) ∧ fit129 j p x

theorem cert129 (a : ↥(candidates129 j d v n)) :
    ∃ t : Fin (v+1) × Bool ↪ Fin n × Fin d,
      ∀ q : Fin n × Fin d → Fin n × Fin d, Function.Involutive q →
      fit129 j q a.val → ∀ i, q (t (i,true)) = t (i,false) := by
  obtain ⟨hv,hn,p,hp,hfp,hx⟩ := (mem_filter.mp a.property).2
  exact prescribe129 hp hfp hx hn hv

def prescribed129 (j : B → ℕ) (d v n : ℕ) (a : ↥(candidates129 j d v n)) :=
  Classical.choose (cert129 a)

theorem bound129 (j : B → ℕ) (d v n : ℕ) (σ : space125 d n) :
    bad129 j d v n σ ≤ overCount128 (prescribed129 j d v) n σ := by
  by_cases h : Even (n*d)
  · rw [bad129,overCount128,dite_eq_left h,dite_eq_left h]
    let p := mate115 (deal125 h) σ
    have hp := mate_involutive115 (deal125 h) σ
    have hn := mate_ne115 (deal125 h) σ
    apply card_le_card_of_surjOn (fun a => a.val)
    intro x hx
    obtain ⟨hr,hd,hv⟩ := (mem_filter.mp hx).2
    let a : ↥(candidates129 j d v n) :=
      ⟨x,mem_filter.mpr ⟨mem_univ _,hv,hd,p,hp,hn,hr⟩⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,Classical.choose_spec (cert129 a) p hp hr⟩,rfl⟩
  simp [bad129,overCount128,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cert129
#print axioms PaperB.Overlap107.bound129
