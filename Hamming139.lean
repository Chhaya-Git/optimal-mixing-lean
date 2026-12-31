module
public import Main137

@[expose] public section

/-! Hamming distance, the number of disagreeing neighbours and the
change of available colours in a coupled pair of legal updates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V C : Type} {G : Network V} {d : ℕ}

def miss139 (s t : G.State C) (x : V) : ℝ := if s.val x = t.val x then 0 else 1

def ham139 [Fintype V] (s t : G.State C) : ℝ := ∑ x, miss139 s t x

def diff139 (s t : G.State C) (x : V) : ℝ := ∑ y ∈ G.nb x, miss139 s t y

theorem miss_nn139 (s t : G.State C) (x : V) : 0 ≤ miss139 s t x :=
  ite_nonneg le_rfl zero_le_one

theorem miss_symm139 (s t : G.State C) (x : V) : miss139 s t x = miss139 t s x := by
  simp only [miss139,eq_comm]

theorem ham_nn139 [Fintype V] (s t : G.State C) : 0 ≤ ham139 s t :=
  sum_nonneg fun x _ => miss_nn139 s t x

theorem ham_le139 [Fintype V] (s t : G.State C) : ham139 s t ≤ (Fintype.card V : ℝ) := by
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun x _ => by unfold miss139; split <;> norm_num
    _ = _ := by simp

theorem ham_one139 [Fintype V] {s t : G.State C} (h : s ≠ t) : 1 ≤ ham139 s t := by
  obtain ⟨x,hx⟩ : ∃ x, s.val x ≠ t.val x := by
    by_contra! ht
    exact h (Subtype.ext (funext ht))
  have he : miss139 s t x = 1 := ite_eq_right hx
  rw [←he]
  exact single_le_sum (fun y _ => miss_nn139 s t y) (mem_univ x)

theorem ham_symm139 [Fintype V] (s t : G.State C) : ham139 s t = ham139 t s :=
  sum_congr rfl fun x _ => miss_symm139 s t x

theorem diff_nn139 (s t : G.State C) (x : V) : 0 ≤ diff139 s t x :=
  sum_nonneg fun y _ => miss_nn139 s t y

theorem diff_symm139 (s t : G.State C) (x : V) : diff139 s t x = diff139 t s x :=
  sum_congr rfl fun y _ => miss_symm139 s t y

theorem diff_sum139 [Fintype V] (hr : ∀ x, (G.nb x).card = d) (s t : G.State C) :
    ∑ x, diff139 s t x = (d:ℝ) * ham139 s t := by
  have h : (∑ x, diff139 s t x) = ∑ x, ∑ _ ∈ G.nb x, miss139 s t x :=
    row_reverse117 G.sym (fun x _ => miss139 s t x)
  rw [h]
  simp only [sum_const,hr,nsmul_eq_mul,ham139,mul_sum]

theorem legal_size139 [Fintype C] (hr : ∀ x, (G.nb x).card = d) (s : G.State C) (x : V) :
    (Fintype.card C : ℝ) - d ≤ ((G.legal x s).card:ℝ) := by
  have h : (univ : Finset C) ⊆ G.legal x s ∪ (G.nb x).image s.val := by
    intro a _
    by_cases ha : a ∈ G.legal x s
    · exact mem_union_left _ ha
    rw [G.allowed] at ha
    push Not at ha
    obtain ⟨y,hy,rfl⟩ := ha
    exact mem_union_right _ (mem_image_of_mem _ hy)
  have hu := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (f := s.val) (s := G.nb x)) _))
  rw [card_univ,hr] at hu
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hu)

theorem legal_diff139 [Fintype C] (s t : G.State C) (x : V) :
    ((G.legal x s \ G.legal x t).card:ℝ) ≤ diff139 s t x := by
  let S := (G.nb x).filter (fun y => s.val y ≠ t.val y)
  have h : G.legal x s \ G.legal x t ⊆ S.image t.val := by
    intro a ha
    obtain ⟨hs,ht⟩ := mem_sdiff.mp ha
    rw [G.allowed] at hs ht
    push Not at ht
    obtain ⟨y,hy,rfl⟩ := ht
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,(hs y hy).symm⟩)
  have he : (S.card : ℝ) = diff139 s t x := by
    unfold S diff139
    rw [←sum_boole]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : s.val y = t.val y <;> simp [miss139,hy]
  rw [←he]
  exact Nat.cast_le.mpr ((card_le_card h).trans card_image_le)

theorem ham_paint139 [Fintype V] [Fintype C] {s t : G.State C} {x : V} {a b : C}
    (ha : a ∈ G.legal x s) (hb : b ∈ G.legal x t) :
    ham139 (G.paint x s a) (G.paint x t b) =
    ham139 s t - miss139 s t x + (if a = b then (0:ℝ) else 1) := by
  have he : ∑ y ∈ univ.erase x, miss139 (G.paint x s a) (G.paint x t b) y =
      ∑ y ∈ univ.erase x, miss139 s t y := by
    refine sum_congr rfl fun y hy => ?_
    have hn := (mem_erase.mp hy).1
    rw [miss139,G.paint_off _ _ hn,G.paint_off _ _ hn,miss139]
  have hm : miss139 (G.paint x s a) (G.paint x t b) x =
      (if a = b then (0:ℝ) else 1) := by rw [miss139,G.paint_at ha,G.paint_at hb]
  rw [ham139,ham139,←add_sum_erase _ _ (mem_univ x),he,hm,
    ←add_sum_erase _ (miss139 s t) (mem_univ x)]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.miss_nn139
#print axioms PaperB.Overlap107.miss_symm139
#print axioms PaperB.Overlap107.ham_nn139
#print axioms PaperB.Overlap107.ham_le139
#print axioms PaperB.Overlap107.ham_one139
#print axioms PaperB.Overlap107.ham_symm139
#print axioms PaperB.Overlap107.diff_nn139
#print axioms PaperB.Overlap107.diff_symm139
#print axioms PaperB.Overlap107.diff_sum139
#print axioms PaperB.Overlap107.legal_size139
#print axioms PaperB.Overlap107.legal_diff139
#print axioms PaperB.Overlap107.ham_paint139
