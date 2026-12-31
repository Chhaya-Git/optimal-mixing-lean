module
public import Event142

@[expose] public section

/-! At every vertex the uniform law on proper colourings has
uniform colour marginal, by swapping two colour names globally. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant
set_option maxHeartbeats 1500000

theorem marginal143 {V : Type} [Fintype V] {G : Network V} {q : ℕ}
    (he : Nonempty (G.State (Fin q))) (v : V) (i : Fin q) :
    tot G.uniform (fun s => if s.val v = i then 1 else 0) = 1/(q:ℝ) := by
  let m (j : Fin q) := tot G.uniform (fun s => if s.val v = j then 1 else 0)
  have h (j : Fin q) : m j = m i := by
    let σ := Equiv.swap j i
    let F (s : G.State (Fin q)) : G.State (Fin q) :=
      ⟨σ ∘ s.val,fun x y h => σ.injective.ne (s.property x y h)⟩
    have hF : Function.Involutive F := by
      intro s
      apply Subtype.ext
      funext x
      exact Equiv.swap_apply_self j i (s.val x)
    let φ : Equiv.Perm (G.State (Fin q)) := ⟨F,F,hF,hF⟩
    unfold m tot
    refine Fintype.sum_equiv φ _ _ fun s => ?_
    have heq : (φ s).val v = i ↔ s.val v = j := by
      change σ (s.val v) = i ↔ _
      exact (show σ j = i from Equiv.swap_apply_left j i) ▸ σ.injective.eq_iff
    simp only [heq,Network.uniform]
  have hm : (∑ j, m j) = 1 := by
    unfold m tot
    rw [sum_comm]
    simpa only [←mul_sum,sum_ite_eq,mem_univ,ite_true,mul_one] using
      (show (∑ s : G.State (Fin q), G.uniform s) = 1 from G.uniform_sum)
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  exact (eq_div_iff hq.ne').mpr ((mul_comm _ _).trans hm)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.marginal143
