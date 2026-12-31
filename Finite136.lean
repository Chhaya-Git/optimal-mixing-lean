module
public import Moments136

@[expose] public section

/-! Two-stage approximation by finite Poisson sums, with the first two cycle counts fixed at zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ} {a t : ℕ → ℝ} {η L : ℝ}

def finite136 (a t : ℕ → ℝ) (f : ℝ → ℝ) (k m : ℕ) : ℝ :=
  simpleLimit136 a * f 0 + cells136 (law125 a) (box125 k m) (tilt125 a t) noShort136 f

theorem trunc136 (hs : Summable (fun i => a i * (t i)^2)) (hL : 0 ≤ L) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      L * (b + (full125 a t - ∑ i ∈ box125 k m, law125 a i * (tilt125 a t i)^2)/b) < η := by
  let b := η/(L+1)
  have h : 0 < b := by unfold b; positivity
  have he : L * b < η := by
    rw [show b = η/(L+1) from rfl,←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < L+1)]
    nlinarith only [hη]
  refine ⟨b,h,?_⟩
  have ht := ((((tendsto_const_nhds (x:=full125 a t)).sub
    (exp_partial125 hs)).div_const b).const_add b).const_mul L
  have hc : L * (b + (full125 a t - exp (∑' i, a i * t i ^ 2)) / b) < η := by
    simpa only [full125,sub_self,zero_div,add_zero] using he
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with k hk
  have ht' := ((((tendsto_const_nhds (x:=full125 a t)).sub
    (square_limit125 a t k)).div_const b).const_add b).const_mul L
  exact ht'.eventually (gt_mem_nhds hk)

theorem fixed136 {X : ∀ n, space125 d n → ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hs : Summable (fun i => means125 d i * (t i)^2))
    (hB : Tendsto (fun n => sq125 (pairLaw125 d n) (X n)) (evenSizes115 d)
      (nhds (full125 (means125 d) t)))
    (hP : ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d))
    (hQ : weighted125 (evenSizes115 d) (pairLaw125 d) X (counts127 d) (means125 d) t)
    (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ n in evenSizes115 d,
      |tested136 (pairLaw125 d n) (X n) (simple125 d n) f - finite136 (means125 d) t f k m| < η := by
  obtain ⟨b,hb,h⟩ := trunc136 hs hL hη
  filter_upwards [h,eventually_ge_atTop 2] with k hk hk'
  let Y := prefix125 (counts127 d) k
  have he : ∀ᶠ n in evenSizes115 d, (fun w => noShort136 (Y n w)) = simple125 d n := by
    filter_upwards [even_eventually125 d] with n hn
    exact funext fun w => propext (prefix_simple136 hk' hn w)
  have hu : Tendsto (fun n => ∑ w, if noShort136 (Y n w) then pairLaw125 d n w else 0)
      (evenSizes115 d) (nhds (simpleLimit136 (means125 d))) := by
    apply (plain136 hd).congr'
    filter_upwards [even_eventually125 d] with n hn
    simp only [selectedMass136,Y,prefix_simple136 hk' hn]
  filter_upwards [hk] with m hm
  have hz := limit_approx136 (box125 k m) noShort136 f hL hf hb
    (Eventually.of_forall fun _ => uniform_law125 _) hB (hP k) (hQ k) hu
    (z:=finite136 (means125 d) t f k m) (η:=η)
    (by simpa only [finite136,sub_self,abs_zero,add_zero] using hm)
  filter_upwards [hz,he] with n hn he'
  rwa [he'] at hn

end PaperB.Overlap107
#print axioms PaperB.Overlap107.trunc136
#print axioms PaperB.Overlap107.fixed136
