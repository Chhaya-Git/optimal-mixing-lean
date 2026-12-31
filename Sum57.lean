module
public import Branch57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

def weightOK (G : Network V) (w : V → V → ℝ) :=
  (∀ x j, 0 ≤ w x j) ∧ (∀ x y, y ∈ G.nb x → ∀ j ∈ G.nb y, j ∉ G.nb x → 1 ≤ w x j)

def work (F : Space i t → V → ℝ) (b : ℝ) (w : V → V → ℝ) (s : Space i t) (x : V) :=
  ∑ v ∈ univ.erase x, w x v * grad F b x v s

lemma sum_price (g : regular G N) (hb : 0 < b) {w : V → V → ℝ} (hw : weightOK G w)
    (F : Space i t → V → ℝ) (s : Space i t) (x : V) :
    ∑ y ∈ N.nb x, price F b x (area G x y) s ≤ work F b w s x := by
  let D := fun y => area G x y \ ball G x
  have dis : Set.PairwiseDisjoint (N.nb x : Set V) D :=
    fun y hy r hr e => g.2.2 _ _ hy _ hr e
  unfold price work
  rw [← sum_biUnion dis]
  have sub : (N.nb x).biUnion D ⊆ univ.erase x := by
    intro v hv
    obtain ⟨y,_,h⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨fun u => (mem_sdiff.mp h).2 (by rw [u]; exact mem_insert_self _ _),mem_univ _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun j _ _ => mul_nonneg (hw.1 x j) (gnn hb F x j s)))
  refine sum_le_sum fun v hv => le_mul_of_one_le_left (gnn hb _ _ _ _) ?_
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hv
  have a := (g.1 _ _ hy).1
  obtain ⟨q,r⟩ := mem_sdiff.mp h
  have k := (mem_union.mp q).resolve_left r
  exact hw.2 x y a v ((mem_insert.mp k).resolve_left fun e =>
    r (by rw [e]; exact mem_insert_of_mem a)) (fun p => r (mem_insert_of_mem p))

end Next57
