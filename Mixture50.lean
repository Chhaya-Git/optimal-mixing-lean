module
public import Empirical50

@[expose] public section

/-! Independent mixtures of coupon draws. A branch first receives
an independent environment. Its final draw may depend arbitrarily
on that environment. -/
noncomputable section
open scoped Classical
open Finset Real Function PaperB Coupon Clipped44 Bounded44
namespace Mixture50
set_option maxHeartbeats 1700000
variable {C Ω J : Type*} [Fintype C] [Fintype Ω] [Fintype J]

def mix (μ : Ω → ℝ) (h : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (d : Ω → Draw C) : Draw C where
  p i := ∑ a, μ a * (d a).p i
  pos i := sum_nonneg fun a _ => mul_nonneg (h a) ((d a).pos i)
  total := by rw [sum_comm]; simp only [← mul_sum,Draw.total,mul_one,h1]

variable {E : J → Type*} [∀ j, Fintype (E j)]
    (μ : ∀ j, E j → ℝ) (h : ∀ j a, 0 ≤ μ j a) (h1 : ∀ j, ∑ a, μ j a = 1)
    (d : ∀ j, E j → Draw C) (f : Finset C → ℝ)

def atoms (d : ∀ j, E j → Draw C) (ω : ∀ j, E j) (js : List J) :=
  js.map fun j => d j (ω j)

omit [Fintype J] in
lemma step (j : J) (js : List J) (hj : j ∉ js) (S : Finset C) (ω : ∀ j, E j) :
    avg1 μ j (fun τ => run f (atoms d τ (j :: js)) S) ω =
      ∑ i, (mix (μ j) (h j) (h1 j) (d j)).p i * run f (atoms d ω js) (S.erase i) := by
  have he (a : E j) : atoms d (update ω j a) js = atoms d ω js := by
    unfold atoms
    exact List.map_congr_left fun k hk => by rw [update_of_ne (show k ≠ j from
      fun h => hj (h ▸ hk))]
  have hq (a : E j) : atoms d (update ω j a) (j :: js) = d j a :: atoms d ω js := by
    change d j (update ω j a j) :: atoms d (update ω j a) js = _
    rw [update_self,he]
  simp only [avg1,hq,run,mix,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem average (js : List J) (hj : js.Nodup) (S : Finset C) :
    Clipped44.mean (prodP μ) (fun ω => run f (atoms d ω js) S) =
      run f (js.map (fun j => mix (μ j) (h j) (h1 j) (d j))) S := by
  induction js generalizing S with
  | nil =>
    simp only [Clipped44.mean,atoms,List.map_nil,run,← sum_mul,sum_prodP μ h1,one_mul]
  | cons j js ih =>
    obtain ⟨hne,hjs⟩ := List.nodup_cons.mp hj
    rw [← mean_avg1 μ h1 j]
    simp only [Clipped44.mean, step μ h h1 d f j js hne, List.map_cons,run,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← ih hjs]
    simp only [Clipped44.mean,mul_sum,mul_left_comm]

end Mixture50
#print axioms Mixture50.average
