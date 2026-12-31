module
public import SignedSparse101

@[expose] public section

/-! Each colour is tested by a full one-site redraw. The relative
estimate uses incidence one and the oscillation of a radius-one ball. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Independent44 Rare44 Redraw48
set_option maxHeartbeats 1600000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {s t : Space G U σ x a} {ℓ : ℝ} {d : ℕ}

def singleton (v : V) (s t : Space G U σ x a) :=
  kernel (fullRule G none) {v} s t

def unitTest (j : Option C) : Test V C := fun _ z v => z v = j

def users (j : Option C) (s : Space G U σ x a) :=
  ∑ y, ind (colour s y = j)

def forecast (j : Option C) (s : Space G U σ x a) :=
  ∑ y, oneMean G none (masks s) (colour s) y j

theorem predict_column (j : Option C) (i : V) (s : Space G U σ x a) :
    ∑ t, singleton i s t * obs (unitTest j) i t =
      oneMean G none (masks s) (colour s) i j :=
  (prediction (fullRule G none) _ (indep_one G i) (unitTest j) i s).trans
    (mean_eq G none (masks s) (colour s) i j)

theorem forecast_eq (j : Option C) (s : Space G U σ x a) :
    forecast j s = predicted100 singleton (obs (unitTest j)) s :=
  sum_congr rfl fun v _ => (predict_column j v s).symm

theorem column_local (j : Option C) (v : V) (s t : Space G U σ x a)
    (hk : 0 < singleton v s t) (i : V) (hi : i ∉ near G 1 v) :
    obs (unitTest j) i s = obs (unitTest j) i t ∧
      ∑ u, singleton i s u * obs (unitTest j) i u =
        ∑ u, singleton i t u * obs (unitTest j) i u := by
  have hf : fixed s t := kernel_fixed _ _ hk
  have hc : agrees G (colour s) (colour t) i := by
    apply close_agree
    intro y hy
    refine kernel_colour _ _ hk y ?_
    intro h
    exact hi ((near_symm G 1 v i).mpr (mem_singleton.mp h ▸ hy))
  rw [predict_column,predict_column,hf.masks_eq]
  have he := col_local none (masks t) j hc
  rw [col,col,hc.1] at he
  refine ⟨?_,by linarith only [he]⟩
  simp only [obs,unitTest,hc.1]

theorem column_bound (hr : ∀ v, (G.nb v).card = d) (j : Option C)
    (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * relative (users j s) (forecast j s) ≤
      8 * CostU50.cost x F + 2 * ((d:ℝ)+1) * normSq F := by
  have hh (y : V) : ((univ.filter fun i => y ∈ ({i} : Finset V)).card:ℝ) ≤ 1 := by
    have he : (univ.filter fun i => y ∈ ({i} : Finset V)) = {y} := by
      ext i
      simp [eq_comm]
    rw [he,card_singleton,Nat.cast_one]
  have hb (v : V) : 2*((near G 1 v).card:ℝ) ≤ 2*((d:ℝ)+1) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (show (near G 1 v).card ≤ d+1 by simpa using near_size hr 1 v)
  have h := charge (fullRule G none) (fun v => {v}) (indep_one G)
    hh (unitTest j) (by positivity) (near G 1) hb (column_local j) F
  rw [mul_one] at h
  simp_rw [forecast_eq]
  exact h

theorem users_bound (h : ObserveU50.Classes G ℓ) (j : Option C)
    (s : Space G U σ x a) : users j s ≤ 4 * Fintype.card V * ℓ / Real.exp ℓ :=
  active_users h (colour s) none (adm s).proper univ (fun y _ => nonblank s y) j

theorem weight_bound (j : Option C) (s : Space G U σ x a) :
    (∑ y, (actual G none (masks s) (colour s)).weight y j) ≤ forecast j s :=
  sum_le_sum fun _ _ => weight_le_mean _ _ _ _ _ _

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.column_local
#print axioms PaperB.Redraw93.Signed101.column_bound
#print axioms PaperB.Redraw93.Signed101.users_bound
#print axioms PaperB.Redraw93.Signed101.weight_bound
