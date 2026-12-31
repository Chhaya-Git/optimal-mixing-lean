module
public import Joint115
public import WordMean107
public import Row117

@[expose] public section

/-! Joint and edge laws for a source with conditional words. At a
source of mass zero no assumption on the word distribution is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {C B : Type} [Fintype C] [Fintype B] {x : C → ℝ}
  {N : C → Finset C} {M D : ℝ}

theorem joint117 {P : C → B → ℝ} (hx : Law x) (hp : ∀ a, 0 < x a → Law (P a)) :
    Law (fun p : C × B => x p.1 * P p.1 p.2) ∧
      entropy (fun p : C × B => x p.1 * P p.1 p.2) =
        entropy x + ∑ a, x a * entropy (P a) := by
  have hr (a : C) : ∑ b, x a * P a b = x a := by
    rw [←mul_sum]
    rcases (hx.nn a).eq_or_lt with ha|ha
    · rw [←ha,zero_mul]
    rw [(hp a ha).total,mul_one]
  refine ⟨⟨?_,?_⟩,entropy_chain115 _ _ _ (fun _ _ => rfl) hr⟩
  · intro p
    rcases (hx.nn p.1).eq_or_lt with ha|ha
    · rw [←ha,zero_mul]
    exact mul_nonneg ha.le ((hp p.1 ha).nn _)
  rw [Fintype.sum_prod_type]
  exact (sum_congr rfl (fun a _ => hr a)).trans hx.total

omit [Fintype B] in
theorem joint_pos117 {P : C → B → ℝ} (hx : Law x) {a : C} {z : B}
    (h : 0 < x a * P a z) : 0 < x a ∧ 0 < P a z := by
  rcases (hx.nn a).eq_or_lt with ha|ha
  · rw [←ha,zero_mul] at h
    exact (lt_irrefl _ h).elim
  exact ⟨ha,pos_of_mul_pos_right h ha.le⟩

theorem off117 {d : ℕ} {P : C → (Fin d → C) → ℝ}
    (hd : 0 < d) (hx : Law x) (hp : ∀ a, 0 < x a → Law (P a))
    (hs : ∀ a, 0 < x a → ∀ z, 0 < P a z → ∀ i, z i ∈ N a) :
    ∀ a b, b ∉ N a → x a * freq (P a) b = 0 := by
  intro a b hb
  rcases (hx.nn a).eq_or_lt with ha|ha
  · rw [←ha,zero_mul]
  rcases ((freq_law (hp a ha) hd).nn b).eq_or_lt with h|h
  · rw [←h,mul_zero]
  obtain ⟨z,hz,i,rfl⟩ := freq_witness h
  exact (hb (hs a ha z hz i)).elim

theorem zero_mass117 {y : C → C → ℝ} (hcard : ∀ i, ((N i).card:ℝ) = D)
    (hM : 0 < M) (hm : M = (Fintype.card C:ℝ)*D)
    (hy : Law (fun p : C × C => y p.1 p.2)) (hoff : ∀ i j, j ∉ N i → y i j = 0) :
    (∑ i, rowMass117 N (fun i j => y i j - 1/M) i) = 0 := by
  have ht := hy.total
  rw [Fintype.sum_prod_type] at ht
  have hr (i : C) : (∑ j ∈ N i, y i j) = ∑ j, y i j :=
    sum_subset (subset_univ _) (fun j _ h => hoff i j h)
  simp only [rowMass117,sum_sub_distrib,hr,sum_const,nsmul_eq_mul,hcard,card_univ]
  rw [ht,←mul_assoc,←hm,mul_one_div,div_self hM.ne',sub_self]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.joint117
#print axioms PaperB.Overlap107.joint_pos117
#print axioms PaperB.Overlap107.off117
#print axioms PaperB.Overlap107.zero_mass117
