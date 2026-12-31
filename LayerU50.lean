module
public import TrimU50

@[expose] public section

/-! The part outside the first neighbourhood is one independent branch. Different branches are disjoint and nonadjacent. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56
namespace LocalU50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C]
  {x y v z : V} {G A : Network V} {L : V → Finset C} {ℓ K : ℝ}
open Next57
open Shape45 (Y mem_ball_child mem_ball_grand)

omit [Fintype V] in
lemma layer (h : kept G x y) : area G x y \ ball G x = Y G x y := by
  ext v
  constructor
  · intro hv
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
    have hvy := (mem_union.mp ha).resolve_left hb
    have hvn : v ≠ y := by rintro rfl; exact hb (mem_insert_of_mem h.1)
    exact mem_erase.mpr ⟨by rintro rfl; exact hb (mem_insert_self _ _),
      (mem_insert.mp hvy).resolve_left hvn⟩
  intro hv
  exact mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_erase.mp hv).2),
    fun k => (mem_insert.mp k).elim (mem_erase.mp hv).1 (grand h hv).1⟩

omit [Fintype V] in
lemma safe (h : kept G x y) : Safe G (ball G x) (area G x y) y := by
  intro j hj hn z hz hz' ha
  have hy : z ∈ Y G x y := layer h ▸ (mem_sdiff.mpr ⟨ha,hz'⟩ :
    z ∈ area G x y \ ball G x)
  rcases mem_insert.mp hj with rfl|hj
  · exact hz' (mem_insert_of_mem hz)
  exact hn (neighbour h hy (mem_ball_child G hj) ((G.sym _ _).mp hz))

omit [Fintype V] in
lemma independent {j : V} (h : kept G x y) (k : kept G x j) (hv : v ∈ Y G x y)
    (hz : z ∈ G.nb v) : z ∉ Y G x j := by
  intro hj
  have he := neighbour h hv (mem_ball_grand G k.1 hj) hz
  exact (grand k hj).1 (he.symm ▸ h.1)

omit [Fintype V] in
theorem regular (G : Network V) : Next57.regular G (N G) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hy
    have h := (mem_N.mp hy).1
    exact ⟨h.1,fun z hz he => (grand h (mem_erase.mpr ⟨he,hz⟩)).1,safe h⟩
  · intro x y hy
    have h := (mem_N.mp hy).1
    refine ⟨subset_union_left,?_⟩
    rw [layer h]
    exact fun _ hv _ hz => independent h h hv hz
  intro x y hy j hj hn
  have h := (mem_N.mp hy).1
  have k := (mem_N.mp hj).1
  rw [layer h,layer k]
  exact disjoint_left.mpr fun _ hv hw => hn ((grand h hv).2.symm.trans (grand k hw).2)

omit [Fintype V] in
theorem separated (G : Network V) : Weight60.separated G (N G) := by
  intro x y hy j hj _
  have h := (mem_N.mp hy).1
  have k := (mem_N.mp hj).1
  rw [layer h,layer k]
  exact fun _ hv _ hz => independent h k hv hz

end LocalU50
#print axioms LocalU50.regular
#print axioms LocalU50.separated
