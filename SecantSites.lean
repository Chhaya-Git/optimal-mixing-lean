module
public import SecantUpdate
public import SecantExtreme
public import SecantFloor

@[expose] public section

/-! Leaving sites out of the generator implements restrictions simultaneously
    on all configurations. No condition is imposed on commutators of close
    pairs. In particular their individual contributions may have either sign. -/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant.Chain

variable {Ω T V : Type*} [Fintype Ω]

lemma pair_sum_r (p f : Ω → ℝ) (s : Finset V) (g : V → Ω → ℝ) :
    pair p f (∑ x ∈ s, g x) = ∑ x ∈ s, pair p f (g x) := by
  simp only [pair, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pair_sum_l (p g : Ω → ℝ) (s : Finset V) (f : V → Ω → ℝ) :
    pair p (∑ x ∈ s, f x) g = ∑ x ∈ s, pair p (f x) g := by
  rw [pair_comm, pair_sum_r]
  exact Finset.sum_congr rfl fun x _ => pair_comm p g (f x)

lemma flow_sum_r (p f : Ω → ℝ) (s : Finset V) (g : V → Ω → ℝ) :
    flow p f (∑ x ∈ s, g x) = ∑ x ∈ s, flow p f (g x) := by
  simp only [flow, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]


variable (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V) (N : V → Finset V)

def gen : Op Ω := ∑ x ∈ U, (X x).site p

def nearby (f : Ω → ℝ) :=
  ∑ x ∈ U, ∑ y ∈ U ∩ N x, pair p ((X x).site p f) ((X y).site p f)

def localComm : Prop :=
  ∀ x y, y ∉ N x → ∀ f, (X y).site p ((X x).Q p f) = (X x).Q p ((X y).site p f)

def edge (i j : Ω) : Prop :=
  ∃ x ∈ U, (X x).label i = (X x).label j ∧ (X x).amp i ≠ 0

def connectedMass (L : ℝ) : Prop := ∀ i : Ω,
  exp (-L) ≤ ∑ j, if Relation.ReflTransGen (edge X U) i j then p j else 0

lemma gen_symm (f g : Ω → ℝ) : pair p f (gen p X U g) = pair p (gen p X U f) g := by
  rw [gen, LinearMap.sum_apply, LinearMap.sum_apply, pair_sum_l, pair_sum_r]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (((X x).Q_symm p _ _).trans ((X x).Q_symm p f ((X x).Q p g))).symm

lemma sum_mass (f : Ω → ℝ) : (∑ x ∈ U, mass p ((X x).Q p f)) = pair p f (gen p X U f) := by
  simp only [Update.Q_mass, gen, LinearMap.sum_apply, pair_sum_r]

lemma mass_nn (hp : ∀ i, 0 < p i) (f : Ω → ℝ) : 0 ≤ mass p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

lemma gen_nn (hp : ∀ i, 0 < p i) (f : Ω → ℝ) : 0 ≤ pair p f (gen p X U f) := by
  rw [← sum_mass]
  exact Finset.sum_nonneg fun _ _ => mass_nn p hp _

lemma const_edge (hp : ∀ i, 0 < p i) (f : Ω → ℝ) (hz : pair p f (gen p X U f) ≤ 0)
    (i j : Ω) (he : edge X U i j) : f i = f j := by
  obtain ⟨x,hx,hij,hp'⟩ := he
  have hq : (X x).Q p f = 0 := by
    by_contra hne
    rw [← sum_mass] at hz
    exact hz.not_gt (Finset.sum_pos' (fun _ _ => mass_nn p hp _) ⟨x,hx,mass_pos hp hne⟩)
  have hm (k) (hk : (X x).amp k ≠ 0) : f k = (X x).avg p f k := by
    have hh := congrFun hq k
    rw [Update.Q_apply] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk)
  have hpj : (X x).amp j ≠ 0 := ((X x).outside i j hij) ▸ hp'
  exact (hm i hp').trans (((X x).same p hij f).trans (hm j hpj).symm)

lemma kernel_bound {M L : ℝ} (hp : ∀ i, 0 < p i)
    (hc : connectedMass p X U L) (f : Ω → ℝ) (hz : pair p f (gen p X U f) ≤ 0) :
    gap p (gen p X U) M L f ≤ 0 := by
  have hfl (i : Ω) : exp (-L) ≤ ∑ j, if f i = f j then p j else 0 := by
    apply (hc i).trans
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · rename_i h
      rw [ite_eq_left (eq_of_reachable (const_edge p X U hp f hz) h)]
    · split
      · exact (hp j).le
      · exact le_rfl
  have he := entropy_of_label_floor hp f hfl (f := f) (fun _ _ h => h)
  have heq := le_antisymm hz (gen_nn p X U hp f)
  unfold gap
  rw [heq, mul_zero, sub_zero]
  exact sub_nonpos.mpr he

lemma far_sum (f : Ω → ℝ) :
    (∑ x ∈ U, ∑ y ∈ U \ N x, pair p ((X x).site p f) ((X y).site p f)) =
      mass p (gen p X U f) - nearby p X U N f := by
  rw [eq_sub_iff_add_eq, ← pair_self, gen, LinearMap.sum_apply, pair_sum_l, nearby,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pair_sum_r]
  have hh : U \ N x = U \ (U ∩ N x) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hh, Finset.sum_sdiff Finset.inter_subset_left]

lemma far_pair (ha : localComm p X N) (x y : V) (hy : y ∉ N x) (f : Ω → ℝ) :
    pair p ((X x).Q p f) ((X y).site p ((X x).Q p f)) =
       pair p ((X x).site p f) ((X y).site p f) := by
  rw [ha x y hy f]
  exact ((X x).Q_symm p ((X x).Q p f) ((X y).site p f)).symm

lemma retained (hp : ∀ i, 0 < p i) (ha : localComm p X N) (x : V) (f : Ω → ℝ)
    {R : Finset V} (hr : R ⊆ U \ N x) :
    pair p ((X x).Q p f) (gen p X R ((X x).Q p f)) ≤
      ∑ y ∈ U \ N x, pair p ((X x).site p f) ((X y).site p f) := by
  rw [gen, LinearMap.sum_apply, pair_sum_r]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hr ?_) ?_
  · intro y _ _
    rw [← Update.Q_mass]
    exact mass_nn p hp _
  · exact le_of_eq (Finset.sum_congr rfl fun y hy =>
      far_pair p X N ha x y (Finset.mem_sdiff.mp hy).2 f)

variable {p X U N} {M L M' L' c h : ℝ}

lemma flow_restrict (hp : ∀ i, 0 < p i) (ha : localComm p X N) (hM : 0 ≤ M')
    (hb : ∀ x ∈ U, ∃ R ⊆ U \ N x, bound p Set.univ (gen p X R) M' L')
    (f : Ω → ℝ) (hf : mass p f = 1) :
    flow p f (gen p X U f) ≤
      M' * (mass p (gen p X U f) - nearby p X U N f) + (L'+2) * pair p f (gen p X U f) := by
  rw [← far_sum, ← sum_mass]
  rw [show flow p f (gen p X U f) = ∑ x ∈ U, flow p f ((X x).site p f) by
    rw [gen, LinearMap.sum_apply, flow_sum_r]]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨R,hr,hR⟩ := hb x hx
  have he := hR ((X x).Q p f) (by intro i hi; exact (hi trivial).elim)
  have hc := mul_le_mul_of_nonneg_left (retained p X U N hp ha x f hr) hM
  linarith only [he, hc, (X x).site_flow p hp f hf]

/-- The cost of one restriction. The constants need only satisfy the two
    displayed recurrences. All operators and functions act on the same space. -/
theorem one_level (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hM : 0 ≤ M') (hde : M = (1+h)*M') (hdL : L'+2 = L+c*M')
    (hc : connectedMass p X U L)
    (hm : ∀ f, c * pair p f (gen p X U f) ≤
       nearby p X U N f + h * mass p (gen p X U f))
    (hb : ∀ x ∈ U, ∃ R ⊆ U \ N x, bound p Set.univ (gen p X R) M' L') :
    bound p Set.univ (gen p X U) M L := by
  refine maximum_principle hp (gen_symm p X U) (fun _ _ i hi => (hi trivial).elim)
    (fun f _ hz => kernel_bound p X U hp hc f hz) ?_
  intro f hf
  have hr := flow_restrict hp ha hM hb f hf.2
  rw [hde]
  rw [hdL] at hr
  linarith only [hr, mul_le_mul_of_nonneg_left (hm f) hM]

#print axioms one_level
end Flags.Secant.Chain
