module
public import Energy52

@[expose] public section

/-! A birth at y changes the component at x only when the common target
is available there. Every ordered four-colouring square has a unique
target for its move at y. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49 Cells50

variable {u b W : ℝ} (f : LState G L → ℝ) {x y : V} {s t r q : LState G L}

lemma value_at (u : ℝ) (h : atSite x s t) :
    v f u s (t.1.val x) x = rate u x s * (f t - f s) := by
  unfold v
  rw [sum_eq_single_of_mem t ((mem_choices x s t).mpr h)]
  · exact ite_eq_left rfl
  · intro a ha ha'
    exact ite_eq_right (fun e => ha' (same_colour ((mem_choices x s a).mp ha) h e))

lemma value_zero (u : ℝ) (i : C) (h : ∀ a ∈ choices x s, a.1.val x ≠ i) :
    v f u s i x = 0 := sum_eq_zero fun a ha => ite_eq_right (h a ha)

omit [Fintype C] in
lemma outside (hy : y ∉ G.nb x) (h : atSite y s r) : act L r x = act L s x := by
  ext a
  simp only [act,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [h z (by rintro rfl; contradiction)]

def birth (u b : ℝ) (x y : V) (s r : LState G L) :=
  actRate b y s / actRate b x s *
    (v f u r (r.1.val y) x - v f u s (r.1.val y) x)^2

def select (u b : ℝ) (x y : V) (s t r : LState G L) :=
  if t.1.val x = r.1.val y then birth f u b x y s r else 0

lemma extract (u b : ℝ) (ne : x ≠ y) (hy : y ∉ G.nb x) (h : atSite y s r) :
    birth f u b x y s r = ∑ t ∈ choices x s, select f u b x y s t r := by
  by_cases hk : ∃ t ∈ choices x s, t.1.val x = r.1.val y
  · obtain ⟨t,ht,e⟩ := hk
    rw [sum_eq_single_of_mem t ht]
    · exact (ite_eq_left e).symm
    · intro t' ht' hn
      exact ite_eq_right (fun eq => hn (same_colour ((mem_choices x s t').mp ht')
        ((mem_choices x s t).mp ht) (eq.trans e.symm)))
  · have h₁ : ∀ a ∈ choices x s, a.1.val x ≠ r.1.val y :=
      fun a ha eq => hk ⟨a,ha,eq⟩
    have h₂ : ∀ a ∈ choices x r, a.1.val x ≠ r.1.val y := by
      intro a ha e
      obtain ⟨t',ht'⟩ := complete ne ((mem_choices x r a).mp ha)
        (at_symm h) (fun p => hy p.1)
      exact hk ⟨t',(mem_choices x s t').mpr ht'.2.2.2,(ht'.2.2.1 x ne).trans e⟩
    rw [sum_eq_zero (fun a ha => show select f u b x y s a r = 0 from ite_eq_right (h₁ a ha))]
    simp [birth,value_zero f u _ h₁,value_zero f u _ h₂]

lemma one_square (hb : 1 ≤ b) (hu : b ≤ u) (hw : 2 ≤ W) (h : u ≤ W*b)
    (ne : x ≠ y) (hy : y ∉ G.nb x) (ok : valid x y s t r q) :
    select f u b x y s t r ≤ W * inc u f x y s t r q := by
  have hb' : 0 < b := by linarith
  have hw' : 0 ≤ W := by linarith
  have hs := nn u y s
  by_cases e : t.1.val x = r.1.val y
  · have eq : q.1.val x = r.1.val y := (ok.2.2.1 x ne).trans e
    have hx : rate u x r = rate u x s := by rw [rate,rate,outside hy ok.2.1]
    have c₁ : v f u s (r.1.val y) x = rate u x s * (f t - f s) := e ▸ value_at f u ok.1
    have c₂ : v f u r (r.1.val y) x = rate u x r * (f q - f r) :=
      eq ▸ value_at f u ok.2.2.2
    rw [select,ite_eq_left e,birth,c₁,c₂,inc,hx,← mul_sub,← mul_sub,mul_pow,mul_pow,
      Real.sq_sqrt (nn _ _ _),← mul_assoc,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_mul_eq_mul_div,div_le_iff₀ (rate_pos hb' x s),sq,← mul_assoc]
    have est := mul_le_mul (upper hb' hb hw h y s) (lower hb' hu x s)
      (nn u x s) (mul_nonneg hw' hs)
    exact le_trans (mul_le_mul_of_nonneg_right est (nn u x s)) (by apply le_of_eq;ring)
  · rw [select,ite_eq_right e,inc]
    positivity

theorem pair (hb : 1 ≤ b) (hu : b ≤ u) (hw : 2 ≤ W) (h : u ≤ W*b)
    (ne : x ≠ y) (hy : y ∉ G.nb x) :
    ∑ s, ∑ r ∈ choices y s, birth f u b x y s r ≤ W * total x y (inc u f x y) := by
  calc
    _ = ∑ s, ∑ t ∈ choices x s, ∑ r ∈ choices y s, select f u b x y s t r := by
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm (s := choices x s)]
      exact sum_congr rfl fun r hr => extract f u b ne hy ((mem_choices y s r).mp hr)
    _ = total x y (fun s t r _ => select f u b x y s t r) := by
      rw [Cells50.split ne (select f u b x y)]
      simp [incompatible,hy]
    _ ≤ _ := by
      unfold Cells50.total
      rw [mul_sum]
      refine sum_le_sum ?_
      rintro ⟨s,t,r,q⟩ ha
      exact one_square f hb hu hw h ne hy (Cells50.member.mp ha)

end Lift52
#print axioms Lift52.pair
