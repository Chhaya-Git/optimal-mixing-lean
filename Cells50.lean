module
public import Moment50

@[expose] public section

/-! A square of legal recolourings. Identity changes are included.
In every mixed increment they contribute zero. The two reversals
and interchange of the axes preserve the counting measure. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Forms50 Moment50
namespace Cells50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t r q : LState G L}

abbrev Four (Ω : Type*) := Ω × Ω × Ω × Ω

def valid (x y : V) (s t r q : LState G L) : Prop :=
  atSite x s t ∧ atSite y s r ∧ atSite y t q ∧ atSite x r q

def cells (G : Network V) (L : V → Finset C) (x y : V) : Finset (Four (LState G L)) :=
  univ.filter fun a => valid x y a.1 a.2.1 a.2.2.1 a.2.2.2

def total (x y : V) (f : LState G L → LState G L → LState G L → LState G L → ℝ) :=
  ∑ a ∈ cells G L x y, f a.1 a.2.1 a.2.2.1 a.2.2.2

lemma member : (s,t,r,q) ∈ cells G L x y ↔ valid x y s t r q := by simp [cells]

lemma first (f : LState G L → LState G L → LState G L → LState G L → ℝ) :
    total x y f = total x y (fun s t r q => f t s q r) := by
  symm
  refine sum_bij (fun a _ => (a.2.1,a.1,a.2.2.2,a.2.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact member.mpr ⟨at_symm a,c,b,at_symm d⟩
  · rintro ⟨s,t,r,q⟩ _ ⟨s',t',r',q'⟩ _ e
    simpa [and_comm,and_left_comm,and_assoc] using e
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact ⟨(t,s,q,r),member.mpr ⟨at_symm a,c,b,at_symm d⟩,rfl⟩

lemma next (f : LState G L → LState G L → LState G L → LState G L → ℝ) :
    total x y f = total x y (fun s t r q => f r q s t) := by
  symm
  refine sum_bij (fun a _ => (a.2.2.1,a.2.2.2,a.1,a.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact member.mpr ⟨d,at_symm b,at_symm c,a⟩
  · rintro ⟨s,t,r,q⟩ _ ⟨s',t',r',q'⟩ _ e
    simpa [and_comm,and_left_comm,and_assoc] using e
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact ⟨(r,q,s,t),member.mpr ⟨d,at_symm b,at_symm c,a⟩,rfl⟩

lemma swap (f : LState G L → LState G L → LState G L → LState G L → ℝ) :
    total x y f = total y x (fun s t r q => f s r t q) := by
  symm
  refine sum_bij (fun a _ => (a.1,a.2.2.1,a.2.1,a.2.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact member.mpr ⟨b,a,d,c⟩
  · rintro ⟨s,t,r,q⟩ _ ⟨s',t',r',q'⟩ _ e
    simpa [and_comm,and_left_comm,and_assoc] using e
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    exact ⟨(s,r,t,q),member.mpr ⟨b,a,d,c⟩,rfl⟩

def incompatible (x y : V) (t r : LState G L) := y ∈ G.nb x ∧ t.1.val x = r.1.val y

omit [Fintype V] [Fintype C] in
lemma blocked (ne : x ≠ y) (h : valid x y s t r q) : ¬ incompatible x y t r := by
  rintro ⟨hy,e⟩
  exact q.1.2 _ _ hy ((h.2.2.1 x ne).trans (e.trans (h.2.2.2 y ne.symm).symm))

omit [Fintype V] in
lemma complete (_ne : x ≠ y) (h : atSite x s t) (g : atSite y s r)
    (ok : ¬ incompatible x y t r) : ∃ q, valid x y s t r q := by
  have ha : t.1.val x ∈ G.legal x r.1 := by
    rw [G.allowed]
    intro v hv
    by_cases e : v = y
    · subst v; exact fun e => ok ⟨hv,e⟩
    rw [g v e, ← h v (fun e => G.loopless _ (e ▸ hv))]
    exact t.1.2 _ _ hv
  let q : LState G L := ⟨G.paint x r.1 (t.1.val x),fun v => by
    by_cases e : v = x
    · subst v; rw [G.paint_at ha]; exact t.2 _
    rw [G.paint_off _ _ e]; exact r.2 _⟩
  refine ⟨q,h,g,?_,fun v e => G.paint_off _ _ e⟩
  intro v hv
  by_cases e : v = x
  · subst v; exact G.paint_at ha
  exact (G.paint_off _ _ e).trans ((g v hv).trans (h v e).symm)

omit [Fintype V] [Fintype C] in
lemma unique (ne : x ≠ y) {q' : LState G L} (h : valid x y s t r q)
    (h' : valid x y s t r q') : q = q' :=
  same_colour h.2.2.2 h'.2.2.2 ((h.2.2.1 _ ne).trans (h'.2.2.1 _ ne).symm)

theorem split (ne : x ≠ y) (F : LState G L → LState G L → LState G L → ℝ) :
    (∑ s, ∑ t ∈ choices x s, ∑ r ∈ choices y s, F s t r) =
      (∑ s, ∑ t ∈ choices x s, ∑ r ∈ choices y s,
        if incompatible x y t r then F s t r else 0) +
      total x y (fun s t r _ => F s t r) := by
  simp only [total,cells,choices,sum_filter,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases h : atSite x s t
  · simp only [h,ite_true,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    by_cases g : atSite y s r
    · rw [ite_eq_left g,ite_eq_left g]
      by_cases ok : incompatible x y t r
      · rw [ite_eq_left ok,eq_comm,add_eq_left]
        exact sum_eq_zero fun q _ => ite_eq_right (fun e => blocked ne e ok)
      · obtain ⟨q,hq⟩ := complete ne h g ok
        rw [ite_eq_right ok,zero_add,sum_eq_single q,ite_eq_left hq]
        · exact fun q' _ hn => ite_eq_right (fun e => hn (unique ne e hq))
        · simp
    · rw [ite_eq_right g,ite_eq_right g,zero_add]
      exact (sum_eq_zero fun _ _ => ite_eq_right (fun a => g a.2.1)).symm
  · rw [ite_eq_right h,ite_eq_right h,zero_add]
    exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right (fun a => h a.1)).symm

end Cells50
#print axioms Cells50.first
#print axioms Cells50.next
#print axioms Cells50.swap
#print axioms Cells50.split
