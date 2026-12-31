module
public import Lift52

@[expose] public section

/-! Exact conditional weights. Backgrounds with zero probability are
included. No division by the mass of a background is needed. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}

def domain (t : LState G L) (i : C) :=
  univ.filter fun x => t.1.val x ≠ i ∧ i ∈ act L t x

def moved (i : C) (s t : LState G L) := users s i \ users t i

def good (i : C) (t : LState G L) (I : Finset V) := I ⊆ domain t i ∧ Indep G I

omit [Fintype C] in
lemma member (i : C) (t : LState G L) (x : V) :
    x ∈ domain t i ↔ t.1.val x ≠ i ∧ i ∈ act L t x := by
  simp [domain]

omit [Fintype C] in
lemma changed (i : C) (s t : LState G L) (x : V) :
    x ∈ moved i s t ↔ s.1.val x = i ∧ t.1.val x ≠ i := by
  simp [moved,user]

lemma retained {i : C} {s t : LState G L} (h : frame i s t) :
    users t i ⊆ users s i := by
  intro x hx
  by_contra e
  exact e ((user s i x).mpr (((frame_iff i s t).mp h x e).symm.trans ((user t i x).mp hx)))

lemma good_moved {i : C} {s t : LState G L} (h : frame i s t) :
    good i t (moved i s t) := by
  constructor
  · intro x hx
    have p := (changed i s t x).mp hx
    rw [member, act_congr L (independent s i) ((user s i x).mpr p.1) ((frame_iff i s t).mp h)]
    exact ⟨p.2, p.1 ▸ mem_act_self L s x⟩
  · intro x hx y hy e
    exact independent s i x (mem_sdiff.mp hx).1 y hy (mem_sdiff.mp e).1

def source (i : C) (t : LState G L) (I : Finset V) (h : good i t I) : LState G L :=
  ⟨⟨fun x => if x ∈ I then i else t.1.val x, by
      intro x y hy
      by_cases hx : x ∈ I
      · simp only [ite_eq_left hx, ite_eq_right (h.2 x hx y hy)]
        exact (mem_filter.mp ((member i t x).mp (h.1 hx)).2).2 y hy
      · by_cases e : y ∈ I
        · simp only [ite_eq_right hx, ite_eq_left e]
          exact ((mem_filter.mp ((member i t y).mp (h.1 e)).2).2 x ((G.sym x y).mp hy)).symm
        · simp only [ite_eq_right hx, ite_eq_right e]
          exact t.1.2 x y hy⟩, by
      intro x
      by_cases hx : x ∈ I
      · simp only [ite_eq_left hx]
        exact (mem_filter.mp ((member i t x).mp (h.1 hx)).2).1
      · simp only [ite_eq_right hx]
        exact t.2 x⟩

lemma source_frame {i : C} {t : LState G L} {I : Finset V} (h : good i t I) :
    frame i (source i t I h) t := by
  refine (frame_iff ..).mpr fun x hx => ?_
  have hn : x ∉ I := fun e => hx ((user ..).mpr (ite_eq_left e))
  exact (ite_eq_right hn).symm

omit [Fintype C] in
lemma source_moved {i : C} {t : LState G L} {I : Finset V} (h : good i t I) :
    moved i (source i t I h) t = I := by
  ext x
  rw [changed]
  by_cases hx : x ∈ I
  · exact iff_of_true ⟨ite_eq_left hx, ((member i t x).mp (h.1 hx)).1⟩ hx
  · exact iff_of_false (fun e => e.2 ((ite_eq_right hx).symm.trans e.1)) hx

lemma moved_source {i : C} {s t : LState G L} (h : frame i s t) :
    source i t (moved i s t) (good_moved h) = s := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ moved i s t
  · exact (ite_eq_left hx).trans ((changed i s t x).mp hx).1.symm
  · refine (ite_eq_right hx).trans ?_
    by_cases hs : x ∈ users s i
    · have hs' := (user s i x).mp hs
      exact (by_contra fun hn => hx ((changed i s t x).mpr ⟨hs',hn⟩) : t.1.val x = i).trans hs'.symm
    · exact (frame_iff ..).mp h x hs

def preimages (i : C) (t : LState G L) :
    {s : LState G L // frame i s t} ≃ {I : Finset V // good i t I} where
  toFun s := ⟨moved i s.1 t, good_moved s.2⟩
  invFun I := ⟨source i t I.1 I.2, source_frame I.2⟩
  left_inv s := Subtype.ext (moved_source s.2)
  right_inv I := Subtype.ext (source_moved I.2)

def residual (i : C) (b : ℝ) (t : LState G L) :=
  ∏ x ∈ users t i, hold b x t

def weight (b : ℝ) (t : LState G L) (I : Finset V) :=
  ∏ x ∈ I, actRate b x t

theorem kernel_eq {i : C} {s t : LState G L} (b : ℝ) (h : frame i s t) :
    kernel i b s t = residual i b t * weight b t (moved i s t) := by
  rw [kernel, ite_eq_left h, residual, weight, moved, ← prod_sdiff (retained h),mul_comm]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    rw [coin, ite_eq_left ((user t i x).mp hx).symm]
    unfold hold actRate
    rw [act_congr L (independent s i) (retained h hx) ((frame_iff i s t).mp h)]
  · refine prod_congr rfl fun x hx => ?_
    rw [coin, ite_eq_right (fun e => (mem_sdiff.mp hx).2 ((user t i x).mpr e.symm))]
    unfold actRate
    rw [act_congr L (independent s i) (mem_sdiff.mp hx).1 ((frame_iff i s t).mp h)]

theorem disintegrate (i : C) (b : ℝ) (t : LState G L) (g : LState G L → ℝ) :
    ∑ s, kernel i b s t * g s = residual i b t *
      ∑ I : {J : Finset V // good i t J}, weight b t I.1 * g (source i t I.1 I.2) := by
  let A := univ.filter fun s : LState G L => frame i s t
  calc
    _ = ∑ s ∈ A, kernel i b s t * g s := by
      exact (sum_subset (filter_subset _ _) (by
        intro s _ h
        have hn : ¬ frame i s t := fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
        rw [kernel, ite_eq_right hn, zero_mul])).symm
    _ = _ := by
      rw [sum_subtype (p := fun s => frame i s t) A (fun s => by simp [A]),mul_sum]
      apply Fintype.sum_equiv (preimages i t)
      rintro ⟨s,h⟩
      change kernel i b s t * g s = residual i b t *
        (weight b t (moved i s t) * g (source i t (moved i s t) (good_moved h)))
      rw [kernel_eq b h, moved_source h, mul_assoc]

end Lift52
#print axioms Lift52.disintegrate
