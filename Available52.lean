module
public import Sum52

@[expose] public section

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49
variable (f : LState G L → ℝ) {i : C} {x y : V}
  {s t r : LState G L} {I : Finset V}

def available (i : C) (t : LState G L) (I : Finset V) (x : V) :=
  x ∈ domain t i ∧ x ∉ I ∧ ∀ y ∈ G.nb x, y ∉ I

omit [Fintype C] in
lemma source_at (h : good i t I) (x : V) :
    (source i t I h).1.val x = if x ∈ I then i else t.1.val x := rfl

omit [Fintype C] in
lemma unchanged (h : good i t I) (hx : ∀ y ∈ G.nb x, y ∉ I) :
    act L (source i t I h) x = act L t x := by
  ext a
  simp only [act,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => ?_
  rw [source_at,ite_eq_right (hx _ hy)]

omit [Fintype C] in
lemma avail_iff (h : good i t I) :
    x ∈ domain (source i t I h) i ↔ available i t I x := by
  rw [member]
  constructor
  · rintro ⟨a,b⟩
    have H (y : V) (hy : y ∈ G.nb x) : y ∉ I := fun e =>
      (mem_filter.mp b).2 y hy ((source_at h y).trans (ite_eq_left e)).symm
    have hx : x ∉ I := fun e => a ((source_at h x).trans (ite_eq_left e))
    rw [unchanged h H] at b
    rw [source_at,ite_eq_right hx] at a
    exact ⟨(member ..).mpr ⟨a,b⟩,hx,H⟩
  · rintro ⟨a,b,c⟩
    rw [source_at,ite_eq_right b,unchanged h c]
    exact (member ..).mp a

omit [Fintype C] in
lemma grow (h : good i t I) (a : available i t I y) : good i t (insert y I) := by
  refine ⟨insert_subset a.1 h.1,?_⟩
  intro v hv z hz e
  rcases mem_insert.mp hv with rfl|hvI <;> rcases mem_insert.mp e with rfl|he
  · exact G.loopless _ hz
  · exact a.2.2 z hz he
  · exact a.2.2 v ((G.sym _ _).mp hz) hvI
  · exact h.2 _ hvI _ hz he

omit [Fintype C] in
lemma change_one (h : good i t I) (a : available i t I y) :
    atSite y (source i t I h) (source i t (insert y I) (grow h a)) := by
  intro v hv
  simp [source_at,hv]

omit [Fintype C] in
lemma goal_colour (h : good i t I) (a : available i t I y) :
    (source i t (insert y I) (grow h a)).1.val y = i := by
  simp [source_at]


lemma idle (u : ℝ) (hx : x ∉ domain s i) :
    v f u s i x = 0 := by
  by_cases e : s.1.val x = i
  · have H := value_at f u (s:=s) (t:=s) (x:=x) (fun _ _ => rfl)
    simpa [e] using H
  apply value_zero
  intro a ha he
  apply hx
  rw [member,act_eq]
  exact ⟨e, he ▸ mem_inter.mpr ⟨a.2 x,Cells50.legal ((mem_choices x s a).mp ha)⟩⟩

lemma no_birth (u b : ℝ) (hy : y ∉ domain s i) (hr : r ∈ choices y s)
    (he : r.1.val y = i) : birth f u b x y s r = 0 := by
  have ha := (mem_choices y s r).mp hr
  have eq : s.1.val y = i := by
    by_contra h
    apply hy
    rw [member,act_eq]
    exact ⟨h, he ▸ mem_inter.mpr ⟨r.2 y,Cells50.legal ha⟩⟩
  have e : r = s := same_colour ha (fun _ _ => rfl) (he.trans eq.symm)
  simp [e,birth]

lemma missing (u b : ℝ) (ne : x ≠ y) (hy : y ∉ G.nb x) (hx : x ∉ domain s i)
    (hr : r ∈ choices y s) (he : r.1.val y = i) :
    birth f u b x y s r = 0 := by
  have ha := (mem_choices y s r).mp hr
  have h' : x ∉ domain r i := by
    rw [member, ha x ne, outside hy ha, ← member]
    exact hx
  simp [birth,he,idle f u hx,idle f u h']

end Lift52
