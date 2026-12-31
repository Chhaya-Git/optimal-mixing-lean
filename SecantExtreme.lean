module
public import SecantCommon
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! A finite weighted maximum principle for an entropy inequality.
    All norms and entropies use the original weights, also on a support. -/

noncomputable section
open Real Filter Set Topology
namespace Flags
namespace Secant

variable {Ω : Type*} [Fintype Ω]

variable {p f g : Ω → ℝ} {D : Set Ω} {A : Op Ω} {M L : ℝ}

lemma square_log_deriv (x : ℝ) :
    HasDerivAt (fun t => plog (t^2)) ((log (x^2)+1)*(2*x)) x := by
  by_cases hx : x = 0
  · subst x
    simp only [mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => 2 * (t * log t)) (𝓝[≠] 0) (𝓝 0) := by
      have hh := (continuous_const (y := (2:ℝ)) |>.mul continuous_mul_log).continuousAt (x := 0)
      simpa using! hh.continuousWithinAt (s := {0}ᶜ) |>.tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp only [plog, zero_add, smul_eq_mul, log_pow, Nat.cast_ofNat, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]
    field_simp
  · have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    exact (Real.hasDerivAt_mul_log (pow_ne_zero 2 hx)).comp (h := fun t : ℝ => t ^ 2) x hd

lemma mass_deriv (p f g : Ω → ℝ) :
    HasDerivAt (fun t : ℝ => mass p (f + t • g)) (2 * pair p f g) 0 := by
  have hi (i : Ω) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => p i * (f i + t * g i)^2) (2 * (p i * (f i * g i))) 0 := by
    have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (g i)).const_add (f i)).fun_pow 2
    convert hd.const_mul (p i) using 1
    norm_num
    ring
  simpa only [mass, tot, pair, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    using HasDerivAt.fun_sum hi

lemma entropy_deriv (g : Ω → ℝ) (hf : mass p f = 1) :
    HasDerivAt (fun t : ℝ => entropy p (f + t • g)) (2 * flow p f g) 0 := by
  have hi (i : Ω) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => p i * plog ((f i + t * g i)^2))
        (2 * (p i * (g i * (f i * log (f i ^ 2)))) + 2 * (p i * (f i * g i))) 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (g i)).const_add (f i)
    have h := ((square_log_deriv _).comp (0:ℝ) hd).const_mul (p i)
    rw [zero_mul, add_zero, one_mul] at h
    rw [show 2 * (p i * (g i * (f i * log (f i ^ 2)))) + 2 * (p i * (f i * g i))
      = p i * ((log (f i ^ 2) + 1) * (2 * f i) * g i) by ring]
    exact h
  have hx := HasDerivAt.fun_sum hi
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hx
  have hm : mass p (f + (0:ℝ) • g) = 1 := by simp [hf]
  have hy := (Real.hasDerivAt_mul_log (show mass p (f + (0:ℝ) • g) ≠ 0 by rw [hm]; norm_num)).comp
    (0:ℝ) (mass_deriv p f g)
  have h := hx.sub hy
  rw [hm, log_one, zero_add, one_mul] at h
  change HasDerivAt _ (2 * flow p f g + 2 * pair p f g - 2 * pair p f g) (0:ℝ) at h
  rw [add_sub_cancel_right] at h
  exact h

lemma energy_deriv (p f : Ω → ℝ) (A : Op Ω)
    (hs : ∀ g h, pair p g (A h) = pair p (A g) h) :
    HasDerivAt (fun t : ℝ => pair p (f+t • A f) (A (f+t • A f))) (2 * mass p (A f)) 0 := by
  have he (t : ℝ) : pair p (f+t • A f) (A (f+t • A f)) =
      pair p f (A f) + t * (pair p f (A (A f)) + pair p (A f) (A f)) +
      t^2 * pair p (A f) (A (A f)) := by
    rw [map_add, map_smul]
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he, hs f (A f), pair_self]
  have hd := ((((hasDerivAt_id' (0:ℝ)).mul_const (mass p (A f) + mass p (A f))).const_add
     (pair p f (A f))).add (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const
     (pair p (A f) (A (A f)))))
  convert hd using 1
  norm_num
  ring

lemma mass_scale (a : ℝ) (p f : Ω → ℝ) : mass p (a • f) = a^2 * mass p f := by
  simp only [mass, tot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma entropy_scale (a : ℝ) (p f : Ω → ℝ) : entropy p (a • f) = a^2 * entropy p f := by
  change (∑ i, p i * plog (((a • f) i)^2)) - plog (mass p (a • f)) =
    a^2 * ((∑ i, p i * plog ((f i)^2)) - plog (mass p f))
  rw [mass_scale, scale_plog, mul_sub, sub_add_eq_sub_sub]
  congr 1
  simp only [mass, tot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, scale_plog]
  ring

lemma gap_scale (a : ℝ) (p : Ω → ℝ) (A : Op Ω) (M L : ℝ) (f : Ω → ℝ) :
    gap p A M L (a • f) = a^2 * gap p A M L f := by
  have he : pair p (a • f) (A (a • f)) = a^2 * pair p f (A f) := by
    simp only [pair, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold gap
  rw [entropy_scale, mass_scale, he]
  ring

lemma gap_continuous (p : Ω → ℝ) (A : Op Ω) (M L : ℝ) : Continuous (gap p A M L) := by
  have hp : Continuous plog := continuous_mul_log
  have hm : Continuous (mass p) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2)
  have hh : Continuous (entropy p) := by
    refine Continuous.sub ?_ (hp.comp hm)
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (hp.comp ((continuous_apply i).pow 2))
  have he : Continuous (fun f => pair p f (A f)) := by
    have ha := A.continuous_of_finiteDimensional
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply i).mul ((continuous_apply i).comp ha))
  exact (hh.sub (continuous_const.mul he)).sub (continuous_const.mul hm)

def sphereOn (p : Ω → ℝ) (D : Set Ω) :=
  { f : Ω → ℝ | supported D f ∧ mass p f = 1 }

lemma sphere_compact (D : Set Ω) (hp : ∀ i, 0 < p i) : IsCompact (sphereOn p D) := by
  have hm : Continuous (mass p) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2)
  have hs : IsClosed {f : Ω → ℝ | supported D f} := by
    simp only [supported, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  let b := fun i => √(1/p i)
  refine (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
    (hs.inter (isClosed_eq hm continuous_const)) ?_
  intro f hf
  have hi (i : Ω) : f i ^ 2 ≤ 1 / p i := by
    rw [le_div_iff₀ (hp i), mul_comm, ← hf.2]
    exact Finset.single_le_sum (f := fun k => p k * (f k)^2)
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i => Real.le_sqrt_of_sq_le (hi i)⟩
  simp only [Pi.neg_apply, neg_le]
  exact Real.le_sqrt_of_sq_le (by simpa using hi i)

lemma mass_pos (hp : ∀ i, 0 < p i) (hne : f ≠ 0) : 0 < mass p f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact tot_pos hp (fun j => sq_nonneg (f j)) i (sq_pos_of_ne_zero hi)

lemma make_unit (hp : ∀ i, 0 < p i) (hf : supported D f) (hne : f ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ a • f ∈ sphereOn p D := by
  have h := mass_pos hp hne
  refine ⟨(√(mass p f))⁻¹, inv_ne_zero (sqrt_pos.2 h).ne', ?_, ?_⟩
  · intro i hi
    simp [hf i hi]
  · rw [mass_scale, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma from_units (hp : ∀ i, 0 < p i)
    (h : ∀ f, f ∈ sphereOn p D → gap p A M L f ≤ 0) :
    ∀ f, supported D f → gap p A M L f ≤ 0 := by
  intro f hf
  by_cases hn : f = 0
  · simp [hn, gap, entropy, ent, tot, plog, pair, mass]
  obtain ⟨a, ha, hx⟩ := make_unit hp hf hn
  have hh := h _ hx
  rw [gap_scale] at hh
  exact nonpos_of_mul_nonpos_right hh (sq_pos_of_ne_zero ha)

lemma extremal (hp : ∀ i, 0 < p i)
    (h : ¬ bound p D A M L) :
    ∃ f ∈ sphereOn p D, ∃ θ : ℝ, 0 < θ ∧ gap p A M (L+θ) f = 0 ∧
      ∀ g, supported D g → gap p A M (L+θ) g ≤ 0 := by
  have hbad : ∃ g ∈ sphereOn p D, 0 < gap p A M L g := by
    by_contra! hh
    apply h
    intro g hg
    have ht := from_units hp hh g hg
    unfold gap at ht
    linarith
  obtain ⟨g,hg,hpos⟩ := hbad
  obtain ⟨f,hf,hmax⟩ := (sphere_compact D hp).exists_isMaxOn ⟨g,hg⟩
    (gap_continuous p A M L).continuousOn
  refine ⟨f, hf, gap p A M L f, hpos.trans_le (hmax hg), ?_, ?_⟩
  · unfold gap
    rw [hf.2]
    ring
  · apply from_units hp
    intro k hk
    have hle : gap p A M L k ≤ gap p A M L f := hmax hk
    unfold gap at hle ⊢
    rw [hk.2] at hle ⊢
    linarith

/-- A logarithmic Sobolev inequality with a mass allowance follows from the
    directional estimate and the bound on zero-energy functions. -/
theorem maximum_principle (hp : ∀ i, 0 < p i)
    (hs : ∀ g h, pair p g (A h) = pair p (A g) h)
    (hpD : ∀ f, supported D f → supported D (A f))
    (hk : ∀ f ∈ sphereOn p D, pair p f (A f) ≤ 0 → gap p A M L f ≤ 0)
    (hd : ∀ f ∈ sphereOn p D, flow p f (A f) ≤ M * mass p (A f) + L * pair p f (A f)) :
    bound p D A M L := by
  by_contra h
  obtain ⟨f,hf,θ,hθ,hzero,hmax⟩ := extremal hp h
  have hpos : 0 < pair p f (A f) := by
    by_contra! hn
    have hk0 := hk f hf hn
    unfold gap at hk0 hzero
    rw [hf.2] at hk0 hzero
    linarith
  have hloc : IsLocalMax (fun t : ℝ => gap p A M (L+θ) (f+t • A f)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change gap p A M (L+θ) _ ≤ gap p A M (L+θ) _
    rw [zero_smul, add_zero, hzero]
    apply hmax
    intro i hi
    simp [hf.1 i hi, hpD f hf.1 i hi]
  have hder := ((entropy_deriv (A f) hf.2).sub ((energy_deriv p f A hs).const_mul M)).sub
    ((mass_deriv p f (A f)).const_mul (L+θ))
  have hid := hloc.hasDerivAt_eq_zero hder
  linarith only [hid, hd f hf, mul_pos hθ hpos]

#print axioms maximum_principle
end Secant
end Flags
