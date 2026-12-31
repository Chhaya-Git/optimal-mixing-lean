module
public import JSDeals

@[expose] public section

/-! A deterministic budget for every directed pool. The first k ranks
are early. A vertex is vulnerable if some alternative colour has no
late stub. The certificate counts all stubs of vulnerable vertices,
including those of vertices never deleted. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 OrbitBV50
set_option maxHeartbeats 1800000

variable {V : Type} [Fintype V] {q d m k : ℕ}
    {A : Finset (Stub V d)} {C : Stub V d → Label (Fin q)}
    {f : V → Fin q} {H : Finset (Deals V d m)} {R : Finset (Rank (Stub V d))}

def vulnerable (f : V → Fin q) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) (v : V) : Prop :=
  ∃ i, i ≠ f v ∧ ∀ s : Stub V d, s.1 = v → (C s).2 = i → (r s).val < k

def risk (f : V → Fin q) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) (i : Label (Fin q)) : Finset (Stub V d) :=
  (pool univ C i).filter fun s => vulnerable f C k r s.1

def early (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) (i : Label (Fin q)) : Finset (Stub V d) :=
  (pool univ C i).filter fun s => (r s).val < k

def safe (f : V → Fin q) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) : Prop :=
  ∀ i : Label (Fin q), i ≠ i.swap → (risk f C k r i).card + (risk f C k r i.swap).card <
    (early C k r i).card

def spent (A : Finset (Stub V d)) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (f : V → Fin q) (r : Rank (Stub V d)) (e : Deals V d m) : Prop :=
  ∀ x ∉ A, vulnerable f C k r x.1 ∨
    ((r x).val < k ∧ vulnerable f C k r (partner e x).1)

theorem reserve {i : Label (Fin q)} (hi : i ≠ i.swap)
    {r : Rank (Stub V d)} (hg : safe f C k r)
    {e : Deals V d m} (he : ∀ s, C (partner e s) = (C s).swap)
    (hs : spent A C k f r e) :
    ∃ x ∈ pool A C i, (r x).val < k := by
  by_contra! hh
  have sub : early C k r i ⊆ risk f C k r i ∪ (risk f C k r i.swap).image (partner e) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    have hc := (in_pool.mp h1).2
    have hx' : x ∉ A := fun h => (hh x (in_pool.mpr ⟨h,hc⟩)).not_gt h2
    rcases hs x hx' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,h⟩)
    refine mem_union_right _ (mem_image.mpr ⟨partner e x,?_,reverse e x⟩)
    exact mem_filter.mpr ⟨in_pool.mpr ⟨mem_univ _,by rw [he,hc]⟩,h.2⟩
  exact (hg i hi).not_ge ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))

theorem after {s t : Stub V d} {r : Rank (Stub V d)}
    {e : Deals V d m} (hs : spent A C k f r e) (ht : partner e s = t)
    (hu : vulnerable f C k r s.1) (hv : (r t).val < k) :
    spent ((A.erase s).erase t) C k f r e := by
  intro x hx
  by_cases h : x = s
  · subst x; exact Or.inl hu
  by_cases j : x = t
  · subst x; refine Or.inr ⟨hv,?_⟩
    rw [←ht,reverse]
    exact hu
  exact hs x fun h' => hx (mem_erase.mpr ⟨j,mem_erase.mpr ⟨h,h'⟩⟩)

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.reserve
#print axioms PaperB.Overlap107.Peel.after
