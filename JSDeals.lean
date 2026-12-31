module
public import JSRanks

@[expose] public section

/-! Uniform matching conditional on all the opposite colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 OrbitBV50
set_option maxHeartbeats 1600000

variable {V I : Type} {d m : ℕ}
theorem in_pool {X J : Type} {A : Finset X} {C : X → J} {i : J} {x : X} :
    x ∈ pool A C i ↔ x ∈ A ∧ C x = i := mem_filter

abbrev Stub (V : Type) (d : ℕ) := V × Fin d
abbrev Label (I : Type) := I × I

def change (x y : Stub V d) (e : Deals V d m) := e.trans (Equiv.swap x y)

theorem reverse (e : Deals V d m) (x : Stub V d) : partner e (partner e x) = x := by
  simp only [partner,Equiv.symm_apply_apply,EdgeBL50.back,Equiv.apply_symm_apply]

theorem conjugate (x y : Stub V d) (e : Deals V d m) (s : Stub V d) :
    partner (change x y e) s = Equiv.swap x y (partner e (Equiv.swap x y s)) := by
  simp [change,partner]

variable {A : Finset (Stub V d)} {C : Stub V d → Label I} {H : Finset (Deals V d m)}

structure Cell (A : Finset (Stub V d)) (C : Stub V d → Label I)
    (H : Finset (Deals V d m)) : Prop where
  paired : ∀ e ∈ H, ∀ s, C (partner e s) = (C s).swap
  live : ∀ e ∈ H, ∀ s ∈ A, partner e s ∈ A
  closed : ∀ x ∈ A, ∀ y ∈ A, C x = C y → ∀ e ∈ H, change x y e ∈ H

theorem swap_label {x y : Stub V d} (h : C x = C y) (s : Stub V d) :
    C (Equiv.swap x y s) = C s := by
  by_cases hx : s = x
  · subst s; simpa using h.symm
  by_cases hy : s = y
  · subst s; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

variable [Fintype V]

theorem initial (C : Stub V d → Label I) (m : ℕ) :
    Cell univ C ((univ : Finset (Deals V d m)).filter fun e =>
      ∀ s, C (partner e s) = (C s).swap) := by
  refine ⟨fun _ he => (mem_filter.mp he).2,fun _ _ _ _ => mem_univ _,?_⟩
  intro x _ y _ h e he
  refine mem_filter.mpr ⟨mem_univ _,fun s => ?_⟩
  rw [conjugate,swap_label h,(mem_filter.mp he).2,swap_label h]

omit [Fintype V] in
theorem fair_cell (hh : Cell A C H) {s : Stub V d} (hs : s ∈ A) (hn : C s ≠ (C s).swap) :
    Fair H (pool A C (C s).swap) (fun e => partner e s) := by
  refine ⟨fun e he => in_pool.mpr ⟨hh.live e he s hs,hh.paired e he s⟩,?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := in_pool.mp hx
  obtain ⟨hy,hy'⟩ := in_pool.mp hy
  refine ⟨change x y,?_,fun e he ha =>
    ⟨hh.closed x hx y hy (hx'.trans hy'.symm) e he,?_⟩⟩
  · intro e f hef
    apply Equiv.ext
    intro z
    exact (Equiv.swap x y).injective (DFunLike.congr_fun hef z)
  have h1 : s ≠ x := fun h => hn (h ▸ hx')
  have h2 : s ≠ y := fun h => hn (h ▸ hy')
  change partner e s = x at ha
  change partner (change x y e) s = y
  rw [conjugate,Equiv.swap_apply_of_ne_of_ne h1 h2,ha,Equiv.swap_apply_left]

omit [Fintype V] in
theorem next_cell (hh : Cell A C H) (s t : Stub V d) :
    Cell ((A.erase s).erase t) C (H.filter fun e => partner e s = t) := by
  refine ⟨fun e he => hh.paired e (mem_filter.mp he).1,?_,?_⟩
  · intro e he x hx
    obtain ⟨he,ht⟩ := mem_filter.mp he
    obtain ⟨hxt,hx⟩ := mem_erase.mp hx
    obtain ⟨hxs,hx⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨fun heq => hxs ?_,mem_erase.mpr ⟨fun heq => hxt ?_,hh.live e he x hx⟩⟩
    · exact (Function.LeftInverse.injective (reverse e)) (heq.trans ht.symm)
    · rw [←ht,←heq,reverse]
  intro x hx y hy h e he
  obtain ⟨hxt,hx⟩ := mem_erase.mp hx
  obtain ⟨hxs,hx⟩ := mem_erase.mp hx
  obtain ⟨hyt,hy⟩ := mem_erase.mp hy
  obtain ⟨hys,hy⟩ := mem_erase.mp hy
  obtain ⟨he,ht⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hh.closed x hx y hy h e he,?_⟩
  rw [conjugate,Equiv.swap_apply_of_ne_of_ne hxs.symm hys.symm,ht,
      Equiv.swap_apply_of_ne_of_ne hxt.symm hyt.symm]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.initial
#print axioms PaperB.Overlap107.Peel.fair_cell
#print axioms PaperB.Overlap107.Peel.next_cell
