module
public import Available52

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

/-- Scaled field indexed by independent sets in the domain of t. -/
def lifted (u b : ℝ) (i : C) (t : LState G L) (I : Finset V) (x : V) :=
  if h : good i t I then v f u (source i t I h) i x / actRate b x t else 0

lemma supported (u b : ℝ) (h : good i t I) (a : ¬ available i t I x) :
    lifted f u b i t I x = 0 := by
  rw [lifted,dite_eq_left h,idle f u (mt (avail_iff h).mp a),zero_div]

lemma identify (u : ℝ) {b : ℝ} (hb : 0 < b) (h : good i t I) (x : V) :
    actRate b x t * lifted f u b i t I x = v f u (source i t I h) i x := by
  rw [lifted,dite_eq_left h,mul_div_cancel₀ _ (rate_pos hb x t).ne']

lemma local_E (u : ℝ) {b : ℝ} (hb : 0 < b) (h : good i t I) :
    E f u b i (source i t I h) =
    ∑ x, actRate b x t * lifted f u b i t I x ^ 2 := by
  refine sum_congr rfl fun x _ => ?_
  by_cases ha : available i t I x
  · have e : actRate b x (source i t I h) = actRate b x t := by
      rw [actRate,unchanged h ha.2.2]; rfl
    rw [e,← identify f u hb h,mul_pow]
    field_simp [(rate_pos hb x t).ne']
  · rw [supported f u b h ha,idle f u (mt (avail_iff h).mp ha)]
    simp

lemma local_J (u : ℝ) {b : ℝ} (hb : 0 < b) (h : good i t I) :
    J f u i (source i t I h) =
    ∑ x, ∑ y ∈ G.nb x, (actRate b x t * lifted f u b i t I x) *
      (actRate b y t * lifted f u b i t I y) := by
  simp_rw [identify f u hb h]; rfl

def jump (i : C) (t : LState G L) (F : Finset V → V → ℝ)
    (I : Finset V) (x y : V) :=
  if y ∉ G.nb x ∧ available i t I x ∧ available i t I y then
    F (insert y I) x - F I x else 0

lemma local_term (u : ℝ) {b : ℝ} (hb : 0 < b) (h : good i t I) (ne : x ≠ y) :
    term f u b i x y (source i t I h) =
      actRate b x t * actRate b y t * jump i t (lifted f u b i t) I x y ^ 2 := by
  by_cases he : y ∈ G.nb x
  · simp [term,jump,he]
  rw [term,ite_eq_right he]
  by_cases ha : available i t I x
  · by_cases hy : available i t I y
    · let r := source i t (insert y I) (grow h hy)
      have h₁ : r ∈ choices y (source i t I h) := (mem_choices ..).mpr (change_one h hy)
      have e : r.1.val y = i := goal_colour h hy
      rw [sum_eq_single_of_mem r h₁]
      · have ey : actRate b y (source i t I h) = actRate b y t := by
          rw [actRate,unchanged h hy.2.2]; rfl
        have ex : actRate b x (source i t I h) = actRate b x t := by
          rw [actRate,unchanged h ha.2.2]; rfl
        rw [ite_eq_left e,birth,e,ey,ex,jump,ite_eq_left (And.intro he ⟨ha,hy⟩)]
        unfold r
        rw [← identify f u hb (grow h hy),← identify f u hb h,← mul_sub,mul_pow]
        field_simp [(rate_pos hb x t).ne']
      · intro r' hr' hn
        exact ite_eq_right fun e' => hn (same_colour ((mem_choices ..).mp hr')
          (change_one h hy) (e'.trans e.symm))
    · simp only [jump,hy,and_false,ite_false,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero]
      refine sum_eq_zero fun r hr => ?_
      split_ifs with e
      · exact no_birth f u b (mt (avail_iff h).mp hy) hr e
      · rfl
  · simp only [jump,ha,false_and,and_false,ite_false,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    refine sum_eq_zero fun r hr => ?_
    split_ifs with e
    · exact missing f u b ne he (mt (avail_iff h).mp ha) hr e
    · rfl

theorem local_H (u : ℝ) {b : ℝ} (hb : 0 < b) (h : good i t I) (w : V → V → ℝ) :
    H f u b w i (source i t I h) =
    ∑ x, ∑ y ∈ univ.erase x, w x y *
      (actRate b x t * actRate b y t * jump i t (lifted f u b i t) I x y ^ 2) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  rw [local_term f u hb h (mem_erase.mp hy).1.symm]

end Lift52
#print axioms Lift52.local_H
