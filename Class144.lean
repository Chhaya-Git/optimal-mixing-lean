module
public import Defs144

@[expose] public section

/-! A single-site redraw changes only one summand in the size of
a colour class. Its quadratic cost is at most the mean class size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Flags Flags.Secant Finset
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

theorem size_sum144 (i : Fin q) (s : G.State (Fin q)) :
    size144 i s = ∑ v, test143 v i s := by
  rw [size144,block144,←sum_boole]
  rfl

theorem mean144 (he : Nonempty (G.State (Fin q))) (i : Fin q) :
    tot G.uniform (size144 i) = (Fintype.card V:ℝ)/q := by
  have ht (x : V) : tot G.uniform (test143 x i) = 1/(q:ℝ) := marginal143 he x i
  calc
    _ = ∑ x, tot G.uniform (test143 x i) := by
      simp only [tot,size_sum144,mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [ht,sum_const,card_univ,nsmul_eq_mul,mul_one_div]

theorem centered_size144 (x : V) (i : Fin q) (s : G.State (Fin q)) :
    size144 i s - G.draw x (size144 i) s =
      test143 x i s - G.draw x (test143 x i) s := by
  let g (t : G.State (Fin q)) := size144 i t - test143 x i t
  have hg (t : G.State (Fin q)) : g t = ∑ v ∈ univ.erase x, test143 v i t := by
    unfold g
    rw [size_sum144,←add_sum_erase _ _ (mem_univ x),add_sub_cancel_left]
  have hfix : G.draw x g s = g s := by
    rw [←G.avg_draw 0]
    refine (G.siteLaw (Fin q) 0 x).fixed G.uniform G.uniform_pos g ?_ s
    intro t u h
    rw [hg,hg]
    refine sum_congr rfl fun v hv => ?_
    rw [test143,test143,G.agree h (mem_erase.mp hv).1]
  have hdraw : G.draw x g s = G.draw x (size144 i) s - G.draw x (test143 x i) s := by
    simp only [Network.draw,g,sum_sub_distrib,sub_div]
  rw [hdraw] at hfix
  unfold g at hfix
  linarith only [hfix]

theorem class_cost144 (he : Nonempty (G.State (Fin q))) (i : Fin q) :
    cost144 G (size144 i) ≤ (Fintype.card V:ℝ)/q := by
  have hcost (x : V) : ∑ s, G.uniform s * (size144 i s - G.draw x (size144 i) s)^2 ≤
      1/(q:ℝ) := by
    simp only [centered_size144]
    have h := local143 (G:=G) x (test143 x i)
      (fun s t h => by simp only [test143,h])
    rw [mass,square143] at h
    have hm : tot G.uniform (test143 x i) = 1/(q:ℝ) := marginal143 he x i
    rw [hm] at h
    refine le_trans ?_ h
    refine single_le_sum (f := fun y : V => ∑ s : G.State (Fin q), G.uniform s *
      (test143 x i s - G.draw y (test143 x i) s)^2) ?_ (mem_univ x)
    intro y _
    exact sum_nonneg fun _ _ => mul_nonneg (G.uniform_pos _).le (sq_nonneg _)
  refine (sum_le_sum (s:=univ) fun x _ => hcost x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.size_sum144
#print axioms PaperB.Overlap107.mean144
#print axioms PaperB.Overlap107.centered_size144
#print axioms PaperB.Overlap107.class_cost144
