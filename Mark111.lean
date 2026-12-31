module
public import Mix111

@[expose] public section

/-! For an event invariant under permutations of the positions, move
the marked draw to the head of the word. The argument uses no division,
so it applies when some marginal probabilities are zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

private def positions111 (q : ℕ) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d → Cell q) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by ext i <;> simp
  right_inv z := by ext i <;> simp

theorem valid_positions111 (a : Cell q) (z : Fin d → Cell q) (σ : Equiv.Perm (Fin d)) :
    valid a (z ∘ σ) ↔ valid a z := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact h j
    · intro b hb
      obtain ⟨i,hi⟩ := h₁ b hb
      exact ⟨σ i,hi⟩
    · intro b hb
      obtain ⟨i,hi⟩ := h₂ b hb
      exact ⟨σ i,hi⟩
  · rintro ⟨h,h₁,h₂⟩
    refine ⟨fun i => h (σ i),?_,?_⟩
    · intro b hb
      obtain ⟨i,hi⟩ := h₁ b hb
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨j,hi⟩
    · intro b hb
      obtain ⟨i,hi⟩ := h₂ b hb
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact ⟨j,hi⟩

private def tagged111 (E : (Fin d → Cell q) → Prop)
    (t : Cell q → ℝ) (u : ℝ) (i : Fin d) :=
  ∑ z : Fin d → Cell q, if E z then
    ∏ j, if j = i then change111 t (z j) else mix111 t u (z j) else 0

private theorem tagged_sum111 (E : (Fin d → Cell q) → Prop) (t : Cell q → ℝ) (u : ℝ) :
    marked111 E t u = ∑ i, tagged111 E t u i := by
  unfold tagged111
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : E z
  · simp only [ite_eq_left h]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_prod_erase _ (fun j => if j = i then change111 t (z j)
      else mix111 t u (z j)) (mem_univ i),ite_eq_left rfl]
    exact congrArg (change111 t (z i) * ·) (prod_congr rfl fun j hj =>
      (ite_eq_right (mem_erase.mp hj).1).symm)
  simp only [ite_eq_right h,sum_const_zero]

private theorem tagged_eq111 (E : (Fin d → Cell q) → Prop)
    (hE : ∀ z (σ : Equiv.Perm (Fin d)), E (z ∘ σ) ↔ E z)
    (t : Cell q → ℝ) (u : ℝ) (i j : Fin d) :
    tagged111 E t u i = tagged111 E t u j := by
  let σ := Equiv.swap j i
  have he : σ j = i := Equiv.swap_apply_left _ _
  refine Fintype.sum_equiv (positions111 q σ) _ _ fun z => ?_
  have hv : E (positions111 q σ z) ↔ E z := hE z σ
  by_cases h : E z
  · rw [ite_eq_left h,ite_eq_left (hv.mpr h)]
    symm
    refine Fintype.prod_equiv σ _ _ fun k => ?_
    have hk : σ k = i ↔ k = j := by rw [←he,σ.injective.eq_iff]
    simp only [hk]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt hv.mp h)]

private theorem tagged_head111 (E : (Fin (d+1) → Cell q) → Prop)
    (t : Cell q → ℝ) (u : ℝ) :
    tagged111 E t u 0 = ∑ b, change111 t b *
      chance (d:=d) (fun z => E (Fin.cons b z)) (mix111 t u) := by
  unfold tagged111 chance
  rw [←Equiv.sum_comp (Fin.consEquiv (n:=d) (fun _ => Cell q)),Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp [Fin.consEquiv_apply,Fin.prod_univ_succ,wordWeight,mul_ite]
  rfl

theorem delete_exchangeable111 (E : (Fin (d+1) → Cell q) → Prop)
    (hE : ∀ z (σ : Equiv.Perm (Fin (d+1))), E (z ∘ σ) ↔ E z)
    (t : Cell q → ℝ) (u : ℝ) :
    marked111 E t u = ((d:ℝ)+1) * ∑ b, change111 t b *
      chance (d:=d) (fun z => E (Fin.cons b z)) (mix111 t u) := by
  rw [tagged_sum111, sum_congr rfl (fun i _ => tagged_eq111 E hE t u i 0),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,tagged_head111]

theorem delete_mark111 (a : Cell q) (t : Cell q → ℝ) (u : ℝ) :
    marked111 (d:=d+1) (valid a) t u = ((d:ℝ)+1) * ∑ b, change111 t b *
      chance (d:=d) (fun z => valid a (Fin.cons b z)) (mix111 t u) :=
  delete_exchangeable111 (valid a) (valid_positions111 a) t u

end PaperB.Overlap107
#print axioms PaperB.Overlap107.valid_positions111
#print axioms PaperB.Overlap107.delete_exchangeable111
#print axioms PaperB.Overlap107.delete_mark111
