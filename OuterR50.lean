module
public import Trials50Replay

@[expose] public section

/-! Exterior rows and the charge for one colour. Only a vertex
outside the frozen set pays this charge. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace OuterR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

def charge (P : Plan G C) (i : C) (y : V) :=
  if i ∈ P.names y then 1/(((P.names y).card:ℝ)-1) else 0

def alpha (P : Plan G C) (T : Finset V) (v : V) (i : C) :=
  ∑ y ∈ G.nb v \ T, charge P i y

def frozen (P : Plan G C) (m : ℕ) := univ.filter (P.frozen m)

variable {P : Plan G C}

omit [Fintype V] in
lemma exponential (ha : 1 < r) : exp (-(1/(r-1))) ≤ 1-1/r := by
  have h1 : 0 < r-1 := by linarith
  have hr : 0 < r := by linarith
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(r-1)))
    (show 0 ≤ 1-1/r from sub_nonneg.mpr ((div_le_one hr).mpr ha.le))
  exact le_trans (by field_simp; linarith) ht

lemma size (hm : 2 ≤ m) (hy : y ∉ frozen P m) :
    (m:ℝ) ≤ (P.names y).card ∧ 1 < ((P.names y).card:ℝ) := by
  have hs : m ≤ (P.names y).card := le_of_not_gt
    (fun h => hy (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr h)⟩))
  exact ⟨by exact_mod_cast hs,by exact_mod_cast hm.trans hs⟩

lemma factor (hm : 2 ≤ m) (hy : y ∉ frozen P m) (i : C) :
    exp (-charge P i y) ≤ P.factor m i y := by
  have h : ¬ P.frozen m y := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [charge,Plan.factor,ite_eq_right h]
  split_ifs
  · exact exponential (size hm hy).2
  simp

lemma total (hm : 2 ≤ m) (hy : y ∉ frozen P m) :
    ∑ i, charge P i y ≤ (m:ℝ)/(m-1) := by
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hs,ht⟩ := size hm hy
  rw [show (∑ i, charge P i y) =
    (P.names y).card * (1/(((P.names y).card:ℝ)-1)) by
      unfold charge
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      simp]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr h)]
  linarith

end OuterR50
#print axioms OuterR50.exponential
#print axioms OuterR50.factor
#print axioms OuterR50.total
