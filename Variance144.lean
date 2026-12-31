module
public import Defs144

@[expose] public section

/-! The spectral gap controls variance by the sum of single-site costs.
The factor from selecting one of the vertices cancels exactly. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant Results110
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ}

theorem cost_eq144 (hn : 0 < Fintype.card V) (f : G.State (Fin q) → ℝ) :
    cost144 G f = (Fintype.card V:ℝ) *
      (mass G.uniform f - pair G.uniform (G.heat f) f) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  let X := G.siteLaw (Fin q) 0
  have hm := Walk.Accuracy.mixed G.uniform_pos X f f
  simp only [X,G.step_eq,pair_self] at hm
  have hp : (∑ x, mass G.uniform ((X x).avg G.uniform f)) +
      Chain.localVariance G.uniform X f = (Fintype.card V:ℝ)*mass G.uniform f := by
    simp only [Chain.localVariance,←sum_add_distrib,Walk.projection G.uniform_pos,
      sum_const,card_univ,nsmul_eq_mul]
  have he : Chain.localVariance G.uniform X f = cost144 G f := by
    simp only [Chain.localVariance,X,G.avg_draw,cost144]
  rw [←he,mul_sub,hm]
  exact eq_sub_of_add_eq' hp

theorem cost_shift144 (f : G.State (Fin q) → ℝ) (c : ℝ) :
    cost144 G (fun s => f s - c) = cost144 G f := by
  have h (x : V) (s : G.State (Fin q)) :
      G.draw x (fun i => f i - c) s = G.draw x f s - c := by
    simp only [Network.draw,sum_sub_distrib,sub_div,sum_const,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (G.size_pos x s).ne']
  simp only [cost144,h,sub_sub_sub_cancel_right]

theorem variance144 (hn : 0 < Fintype.card V) (hg : estimates142 d G) (hq : Q d q)
    (f : G.State (Fin q) → ℝ) :
    mass G.uniform (fun s => f s - tot G.uniform f) ≤ 2*10^10 * cost144 G f := by
  let _ : Nonempty (G.State (Fin q)) := (hg.1 q hq).1
  let g := fun s => f s - tot G.uniform f
  have h0 : tot G.uniform g = 0 := by
    simp only [tot,g,mul_sub,sum_sub_distrib,←sum_mul,G.uniform_sum,one_mul,sub_self]
  have h := (hg.2 q hq).1 g h0
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hn),
    mul_comm _ (Fintype.card V:ℝ),←cost_eq144 hn] at h
  have he : cost144 G g = cost144 G f := cost_shift144 f _
  rw [he] at h
  change mass G.uniform g ≤ _
  linarith only [h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cost_eq144
#print axioms PaperB.Overlap107.cost_shift144
#print axioms PaperB.Overlap107.variance144
