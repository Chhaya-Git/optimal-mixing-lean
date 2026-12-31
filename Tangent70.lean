module
public import Round70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


def lap (G : Network V) (y : V → ℝ) (x : V) := exp (-∑ z ∈ G.nb x, y z)
def response (G : Network V) (L : ℝ) (T : Finset V) (x : V) :=
  exp (-L*CutsC50.count G T x)

lemma tangent (x y : ℝ) : exp (-x) + exp (-x)*x ≤ exp (-y) + exp (-x)*y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [←exp_add,show -x+(x-y) = -y by ring] at h
  linarith

lemma dual (G : Network V) (f g : V → ℝ) :
    ∑ x, f x*(∑ y ∈ G.nb x, g y) = ∑ x, (∑ y ∈ G.nb x, f y)*g x := by
  simp only [mul_sum,sum_mul]
  calc
    _ = ∑ x, ∑ y, if y ∈ G.nb x then f x*g y else 0 := by simp only [Fintype.sum_ite_mem]
    _ = ∑ y, ∑ x, if x ∈ G.nb y then f x*g y else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        if_congr (G.sym _ _) rfl rfl
    _ = _ := by simp only [Fintype.sum_ite_mem]

omit [Fintype V] in
lemma exact_row (G : Network V) (x : V) :
    lap G (select T L) x = response G L T x := by
  unfold lap response CutsC50.count select
  rw [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,neg_mul,mul_comm]

theorem rounding (hk : 0 < k) (hn : k ≤ Fintype.card V) (G : Network V)
    (y : V → ℝ) (hy : ∀ x, 0 ≤ y x) (hy' : ∀ x, y x ≤ L)
    (hs : k*L ≤ ∑ x, y x) :
    ∃ T : Finset V, T.card = k ∧ ∑ x, lap G y x ≤ ∑ x, response G L T x := by
  let w := fun x => ∑ z ∈ G.nb x, lap G y z
  obtain ⟨T,ht,he⟩ := cheap hk hn w y (fun x => sum_nonneg fun z _ => (exp_pos _).le) hy hy' hs
  have h (x : V) : lap G y x + lap G y x*(∑ z ∈ G.nb x, y z) ≤
      response G L T x + lap G y x*(∑ z ∈ G.nb x, select T L z) := by
    rw [←exact_row];exact tangent _ _
  have s := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,dual,dual G (lap G y) (select T L)] at s
  unfold w at he
  exact ⟨T,ht,by linarith only [s,he]⟩
#print axioms rounding
end Moment70
