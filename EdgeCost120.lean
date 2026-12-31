module
public import Normalize120
public import EdgeKL117
public import Score120
public import Radius117

@[expose] public section

/-! Uniform entropy deficit on the allowed directed ports. Only the
support and size of the empirical edge perturbation are needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {N : C → Finset C} {d : ℕ} {M D : ℝ}

theorem edge_cost120 (hd : 0 < d) (hcard : ∀ i, ((N i).card:ℝ) = D)
    (hD : 0 < D) (hM : 0 < M) (hm : M = (Fintype.card C:ℝ)*D)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hc : ∀ i j, j ∈ N i → |shift117 M (centre115 f) (words115 f) i j| ≤ radius117 d M) :
    log M - entropy (emp115 (ports115 f)) ≤
      (1+1/(100*(d:ℝ)))*M*normSq117 N (shift117 M (centre115 f) (words115 f))/2 := by
  let y (a b : C) := centre115 f a * freq (words115 f a) b
  have he : emp115 (ports115 f) = fun p => y p.1 p.2 :=
    funext fun p => ports_eq115 f p.1 p.2
  have hy : Law (fun p : C × C => y p.1 p.2) := he ▸ ports_law115 f hd
  have ho := off117 hd (centre_law115 f) (words_law115 f)
    (fun a _ z hz => words_support115 f (E:=fun b w => ∀ i, w i ∈ N b) hv a z hz)
  have hz := zero_mass117 (y:=y) hcard hM hm hy ho
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hη : 0 < 1/(100*(d:ℝ)) := by positivity
  have hη' : 1/(100*(d:ℝ)) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hd'])
  rw [he]
  exact edge_bound117 (y:=y) hM hη hη' hy ho hz (radius_test117 hcard hD hd' hM hc).1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.edge_cost120
