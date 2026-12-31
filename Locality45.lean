module
public import Centre45

@[expose] public section

/-! # Locality of the region after a central test

Every test redraws at distance at most two from the selected direction.
Short-list membership can then change only within distance three, and
the next five levels expand the affected neighbourhood by at most five.
-/
noncomputable section
open scoped Classical
open Finset PaperB Independent44 Shape45 Boundary44
namespace Locality45

variable {V : Type*}

/-- Reachable with at most n edges, by appending the last edge. -/
def reach (G : Network V) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n+1, x, y => reach G n x y ∨ ∃ v ∈ G.nb y, reach G n x v

theorem reach_zero (G : Network V) (x y : V) : reach G 0 x y ↔ x = y := Iff.rfl

theorem reach_succ (G : Network V) (n : ℕ) (x y : V) :
    reach G (n+1) x y ↔ reach G n x y ∨ ∃ v ∈ G.nb y, reach G n x v := Iff.rfl

variable {G : Network V}

theorem mono {m n : ℕ} {x y : V} (h : m ≤ n) (hx : reach G m x y) : reach G n x y := by
  induction n, h using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact (reach_succ G n _ _).mpr (Or.inl ih)

theorem step {n : ℕ} {x y v : V} (hx : reach G n x v) (hv : v ∈ G.nb y) :
    reach G (n+1) x y := (reach_succ G n _ _).mpr (Or.inr ⟨v,hv,hx⟩)

theorem sites {u p x y : V} (hy : y ∈ U G u p x) : reach G 2 u y := by
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hy
  have hyj : y ∈ G.nb j := (mem_erase.mp hv).2
  exact step (step ((reach_zero G u u).mpr rfl)
    ((G.sym _ _).mp (I_mem G hj))) ((G.sym _ _).mp hyj)

theorem lev_eq {A B : V → Prop} {u : V} {n : ℕ}
    (h : ∀ y, ¬ reach G n u y → (A y ↔ B y)) (D : ℕ) (i : ℕ) :
    ∀ y, ¬ reach G (n+i) u y → (lev G.nb A D i y ↔ lev G.nb B D i y) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro y hy
    have he : (G.nb y).filter (lev G.nb A D i) = (G.nb y).filter (lev G.nb B D i) :=
      filter_congr fun v hv => ih v fun h => hy (step h hv)
    rw [lev_succ, lev_succ, he]

theorem inT_eq {A B : V → Prop} {u : V} {n : ℕ}
    (h : ∀ y, ¬ reach G n u y → (A y ↔ B y)) (D m : ℕ)
    (y : V) (hy : ¬ reach G (n+(m+1)) u y) :
    inT G.nb A D m y ↔ inT G.nb B D m y := by
  have he (i : ℕ) (hi : i ≤ m+1) : lev G.nb A (2*D) i y ↔ lev G.nb B (2*D) i y :=
    lev_eq h _ i y (fun hc => hy (mono (Nat.add_le_add_left hi n) hc))
  constructor
  · rintro ⟨i,h₁,h₂,h₃⟩
    exact ⟨i,h₁,h₂,(he i h₂).mp h₃⟩
  · rintro ⟨i,h₁,h₂,h₃⟩
    exact ⟨i,h₁,h₂,(he i h₂).mpr h₃⟩

variable {C : Type*} [Fintype V] [Fintype C] {L : V → Finset C} {ℓ : ℝ}

omit [Fintype C] in
theorem short_eq {s t : LState G L} {u : V} {n : ℕ}
    (h : ∀ y, ¬ reach G n u y → s.1.val y = t.1.val y) (y : V)
    (hy : ¬ reach G (n+1) u y) : Frame45.short L ℓ s y ↔ Frame45.short L ℓ t y := by
  have he : act L s y = act L t y := by
    ext c
    simp only [act, mem_filter]
    refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
    rw [h v fun hc => hy (step hc hv)]
  unfold Frame45.short
  rw [he]

theorem redraw {u p x : V} {s t : LState G L} {m : ℕ}
    (hp : 0 < (experiment L (U G u p x) m).P s t) :
    ∀ y, ¬ reach G 8 u y → (Centre45.region G L ℓ y s ↔ Centre45.region G L ℓ y t) := by
  have hoff := (Root44.support L m (U_indep G u p x) hp).1
  have he : ∀ y, ¬ reach G 2 u y → s.1.val y = t.1.val y :=
    fun y hy => (hoff y fun hh => hy (sites hh)).symm
  exact inT_eq (short_eq (ℓ:=ℓ) he) (Size45.D ℓ) 4

/-- The selected direction may be arbitrary in this estimate. It need
not have positive weight in the walk expansion. -/
theorem edit (x z : V) (a : Option (Fin 4 × V × V)) (s t : LState G L)
    (hp : 0 < (Rec45.centreDraw G L ℓ x z a).P s t) :
    ∃ u : V, ∀ y, ¬ reach G 8 u y →
      (Centre45.region G L ℓ y s ↔ Centre45.region G L ℓ y t) := by
  rcases a with _ | ⟨_,u,p⟩
  · exact ⟨z, redraw (u:=z) (p:=z) (x:=x) (m:=Cutoff45.lim ℓ) hp⟩
  · exact ⟨u, redraw (u:=u) (p:=p) (x:=x) (m:=Cutoff45.lim ℓ) hp⟩

end Locality45

#print axioms Locality45.edit
