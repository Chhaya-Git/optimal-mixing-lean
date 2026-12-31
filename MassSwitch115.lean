module
public import Histogram115

@[expose] public section

/-! Exchange two labels at one position. The change in each count is
independent of the position and of the rest of the assignment. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type}

def switch115 (i : I) (a b : A) : (I → A) ≃ (I → A) :=
  Equiv.piCongrRight fun j => if j = i then Equiv.swap a b else Equiv.refl A

theorem switch_here115 {g : I → A} {i : I} {a : A} (h : g i = a) (b : A) :
    switch115 i a b g i = b := by
  simp [switch115,h]

theorem switch_away115 (g : I → A) {i j : I} (h : j ≠ i) (a b : A) :
    switch115 i a b g j = g j := by
  simp [switch115,h]

variable [Fintype I]

theorem switch_prod115 (p : A → ℝ) {g : I → A} {i : I} {a : A} (h : g i = a) (b : A) :
    (∏ j, p (g j))*p b = (∏ j, p (switch115 i a b g j))*p a := by
  have he : ∏ j ∈ univ.erase i, p (switch115 i a b g j) =
      ∏ j ∈ univ.erase i, p (g j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [switch_away115 g (mem_erase.mp hj).1]
  rw [←mul_prod_erase _ _ (mem_univ i),
    ←mul_prod_erase univ (fun j => p (switch115 i a b g j)) (mem_univ i),
    he,switch_here115 h,h]
  ring

theorem switch_hist115 {g : I → A} {i : I} {a : A} (h : g i = a) (b c : A) :
    hist115 (switch115 i a b g) c + (if a = c then 1 else 0) =
      hist115 g c + (if b = c then 1 else 0) := by
  have he : ∑ j ∈ univ.erase i, (if switch115 i a b g j = c then 1 else 0 : ℕ) =
      ∑ j ∈ univ.erase i, (if g j = c then 1 else 0 : ℕ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [switch_away115 g (mem_erase.mp hj).1]
  have he' (z : I → A) : hist115 z c =
      ∑ j, (if z j = c then 1 else 0 : ℕ) := by simp [hist115]
  rw [he',he',←add_sum_erase univ _ (mem_univ i),
    ←add_sum_erase univ (fun j => if g j = c then 1 else 0) (mem_univ i),
    he,switch_here115 h,h]
  omega

theorem table_iff_hist115 {f g : I → A} :
    table115 f = table115 g ↔ ∀ a, hist115 f a = hist115 g a := by
  constructor
  · exact fun h a => congrArg Fin.val (congrFun h a)
  · exact fun h => funext fun a => Fin.ext (h a)

theorem switch_table115 {f g : I → A} {i j : I} {a : A} (hf : f i = a)
    (hg : g j = a) (he : table115 f = table115 g) (b : A) :
    table115 (switch115 i a b f) = table115 (switch115 j a b g) := by
  apply table_iff_hist115.mpr
  intro c
  have h₁ := switch_hist115 hf b c
  have h₂ := switch_hist115 hg b c
  rw [table_iff_hist115.mp he c] at h₁
  omega

end PaperB.Overlap107
#print axioms PaperB.Overlap107.switch_prod115
#print axioms PaperB.Overlap107.switch_hist115
#print axioms PaperB.Overlap107.switch_table115
