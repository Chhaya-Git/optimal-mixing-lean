module
public import Remove63

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

structure Partial (G : Network V) (X A : Finset V) (D : V → Finset V) (t : ℝ) : Prop where
  sub : ∀ x, D x ⊆ lost G X A x
  cap : ∀ x, ((D x).card : ℝ) ≤ t
  full : ∀ x ∈ A, ∀ y ∈ lost G X A x, y ∈ D x ↔ x ∉ D y

omit [Fintype V] in
lemma extend {x : V} {A : Finset V} (_hx : x ∈ A) (ht : ((lost G X A x).card:ℝ) ≤ t)
    (e : Partial G X (A.erase x) D t) :
    Partial G X A (fun v => if v = x then lost G X A v else D v) t := by
  constructor
  · intro v y hy
    split at hy
    · exact hy
    obtain ⟨a,b,c⟩ := mem_lost.mp (e.sub v hy)
    exact mem_lost.mpr ⟨a,(mem_erase.mp b).2,c⟩
  · intro v
    split
    · subst v; exact ht
    exact e.cap v
  intro v hv y hy
  obtain ⟨a,b,c⟩ := mem_lost.mp hy
  have sym : v ∈ lost G X A y := mem_lost.mpr ⟨(G.sym _ _).mp a,hv,or_comm.mp c⟩
  have no (w : V) : x ∉ D w := fun h => notMem_erase _ _ (mem_lost.mp (e.sub w h)).2.1
  by_cases e₁ : v = x
  · subst v
    have ne : y ≠ x := by intro h; subst y;exact G.loopless x a
    simp [ne,hy,no]
  by_cases e₂ : y = x
  · subst y
    simp [e₁,sym,no]
  rw [ite_eq_right e₁, ite_eq_right e₂]
  exact e.full v (mem_erase.mpr ⟨e₁,hv⟩) y (mem_lost.mpr ⟨a,mem_erase.mpr ⟨e₂,b⟩,c⟩)

omit [Fintype V] in
lemma greedy (ht : 0 ≤ t) (light : ∀ A : Finset V, A.Nonempty →
    ∃ x ∈ A, ((lost G X A x).card:ℝ) ≤ t) (A : Finset V) :
    ∃ D, Partial G X A D t := by
  induction A using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ => by simpa using ht,
        fun x hx => (notMem_empty x hx).elim⟩
    obtain ⟨x,hx,he⟩ := light S h
    obtain ⟨D,k⟩ := ih _ (erase_ssubset hx)
    exact ⟨_,extend hx he k⟩

end Rows63
