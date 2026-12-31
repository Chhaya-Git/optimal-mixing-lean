module
public import Finite136
public import Cauchy136
public import Transfer136
public import Mean136

@[expose] public section

/-! Convergence of every Lipschitz test of the normalized graph count to the iterated finite Poisson formula. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ}

def graphTest136 (d q : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  graphMean136 d (fun G : Network (Fin n) =>
    f (exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G))

def poissonTest136 (d q : ℕ) (f : ℝ → ℝ) (k m : ℕ) : ℝ :=
  finite136 (means125 d) (biases125 d q) (fun x => f (first134 d q * x)) k m /
    simpleLimit136 (means125 d)

theorem tests136 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ y : ℝ, Tendsto (graphTest136 d q f) (evenSizes115 d) (nhds y) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        |poissonTest136 d q f k m - y| < η := by
  have H := scale_of_band (band135 hq hl hb).1 hl rfl rfl hb
  have hd := H.params117.2.2.1
  have : (evenSizes115 d).NeBot := evenSizes115.infinite d
  obtain ⟨ε,he,hB,hP,hQ⟩ := moments136 hq hl hb hs
  let g := fun x => f (first134 d q * x)
  have hg : ∀ x y, |g x - g y| ≤ first134 d q * |x-y| := by
    intro x y
    apply (hf _ _).trans
    rw [←mul_sub,abs_mul,abs_of_pos H.first134_pos]
  obtain ⟨z,hz,hz'⟩ := double_limit136 (fun _ hη =>
    fixed136 hd H.first134_pos.le hg H.square125 hB hP hQ hη)
  have ht := (H.transfer136 he f hf).add hz
  have ht' : Tendsto (fun n => simpleMass136 d n * graphTest136 d q f n)
      (evenSizes115 d) (nhds z) := by
    simpa only [tested136,g,sub_add_cancel,zero_add,graphTest136] using ht
  have hu : Tendsto (simpleMass136 d) (evenSizes115 d) (nhds (simpleLimit136 (means125 d))) :=
    plain136 hd
  have hp := simple_pos136 (means125 d)
  refine ⟨z / simpleLimit136 (means125 d),?_,?_⟩
  · refine (ht'.div hu hp.ne').congr' ?_
    filter_upwards [hu.eventually (lt_mem_nhds hp)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  intro η hη
  filter_upwards [hz' _ (mul_pos hη hp)] with k hk
  filter_upwards [hk] with m hm
  rw [poissonTest136,←sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact hm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tests136
