module
public import SecantCommon

@[expose] public section

/-!
# Accounting for retained sites after a restriction

A site x has a symmetric square root Q x of its contribution to the generator.
The far sites F x commute with Q x. The sites R x remaining after closure
form an arbitrary subset of F x. They respect the partition into pieces at x.
All sums use the original weights, also on empty pieces.
-/

noncomputable section
open scoped Classical
namespace Flags.Secant

variable {Ω V T : Type*}

/-- Keep the coordinates with the specified label and set all others to zero. -/
def Piece (l : Ω → T) (t : T) (f : Ω → ℝ) : Ω → ℝ :=
  fun i => if l i = t then f i else 0

lemma piece_supported {D : Set Ω} {f : Ω → ℝ} (l : Ω → T) (t : T)
    (hf : supported D f) : supported {i | i ∈ D ∧ l i = t} (Piece l t f) := by
  intro i hi
  unfold Piece
  split
  · rename_i h
    exact hf i (fun hD => hi ⟨hD,h⟩)
  · rfl

variable [Fintype Ω] {p : Ω → ℝ}

/-- Contributions indexed by sites and a labelling of the configurations
at each site. No relation between the labels at different sites is needed. -/
structure FarSystem (p : Ω → ℝ) (V T : Type*) where
  Q : V → Op Ω
  F : V → Finset V
  R : V → Finset V
  label : V → Ω → T
  Q_symm : ∀ x f g, pair p (Q x f) g = pair p f (Q x g)
  retained : ∀ x, R x ⊆ F x
  commute : ∀ x y, y ∈ F x → ∀ f, Q y (Q y (Q x f)) = Q x (Q y (Q y f))
  preserve : ∀ x y, y ∈ R x → ∀ t f,
    Q y (Q y (Piece (label x) t f)) = Piece (label x) t (Q y (Q y f))

lemma sum_piece_pair [Fintype T] (p : Ω → ℝ) (l : Ω → T) (f g : Ω → ℝ) :
    (∑ t, pair p (Piece l t f) (Piece l t g)) = pair p f g := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (l i)]
  · simp [Piece]
  · intro t _ ht
    simp [Piece, Ne.symm ht]
  · simp

lemma sum_piece_mass [Fintype T] (p : Ω → ℝ) (l : Ω → T) (f : Ω → ℝ) :
    (∑ t, mass p (Piece l t f)) = mass p f := by
  simpa only [pair_self] using sum_piece_pair p l f f

private lemma ent_sum_le (hp : ∀ i, 0 < p i) (s : Finset T) (X : T → Ω → ℝ)
    (hx : ∀ t i, 0 ≤ X t i) :
    ent p (fun i => ∑ t ∈ s, X t i) ≤ ∑ t ∈ s, ent p (X t) := by
  induction s using Finset.induction_on with
  | empty => simp [ent, tot, plog]
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    have h := ent_subadd hp (hx t) (Y := fun i => ∑ u ∈ s, X u i)
      (fun i => Finset.sum_nonneg fun u _ => hx u i)
    exact h.trans (add_le_add le_rfl ih)

lemma entropy_le_pieces [Fintype T] (hp : ∀ i, 0 < p i) (l : Ω → T) (f : Ω → ℝ) :
    entropy p f ≤ ∑ t, entropy p (Piece l t f) := by
  have ht (i : Ω) : (∑ t, (Piece l t f i)^2) = (f i)^2 := by
    rw [Finset.sum_eq_single (l i)]
    · simp [Piece]
    · intro t _ h
      simp [Piece, Ne.symm h]
    · simp
  have h := ent_sum_le hp Finset.univ (fun t i => (Piece l t f i)^2)
    (fun _ _ => sq_nonneg _)
  simpa only [ht, entropy] using h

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

namespace FarSystem

variable (S : FarSystem p V T)

def site (x : V) : Op Ω := (S.Q x).comp (S.Q x)

def A [Fintype V] : Op Ω := ∑ x, S.site x

def B [Fintype V] (f : Ω → ℝ) :=
  ∑ x, ∑ y ∈ (S.F x)ᶜ, pair p (S.site x f) (S.site y f)

def A' (x : V) : Op Ω := ∑ y ∈ S.R x, S.site y

def child (x : V) (t : T) (f : Ω → ℝ) : Ω → ℝ := Piece (S.label x) t (S.Q x f)

lemma site_symm (x : V) (f g : Ω → ℝ) : pair p (S.site x f) g = pair p f (S.site x g) :=
  (S.Q_symm x (S.Q x f) g).trans (S.Q_symm x f (S.Q x g))

lemma site_mass (x : V) (f : Ω → ℝ) : mass p (S.Q x f) = pair p f (S.site x f) :=
  (pair_self p (S.Q x f)).symm.trans (S.Q_symm x f (S.Q x f))

lemma site_nonneg (hp : ∀ i, 0 < p i) (x : V) (f : Ω → ℝ) :
    0 ≤ pair p f (S.site x f) := by
  rw [← S.site_mass]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

lemma far_pair (f : Ω → ℝ) (x y : V) (hy : y ∈ S.F x) :
    pair p (S.Q x f) (S.site y (S.Q x f)) = pair p (S.site x f) (S.site y f) := by
  rw [show S.site y (S.Q x f) = S.Q x (S.site y f) from S.commute x y hy f]
  exact (S.Q_symm x (S.Q x f) (S.site y f)).symm

lemma child_cost [Fintype T] (f : Ω → ℝ) (x : V) :
    (∑ t, pair p (S.child x t f) (S.A' x (S.child x t f))) =
    ∑ y ∈ S.R x, pair p (S.site x f) (S.site y f) := by
  simp only [A', LinearMap.sum_apply, pair_sum_r]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have he (t : T) : S.site y (S.child x t f) =
      Piece (S.label x) t (S.site y (S.Q x f)) := S.preserve x y hy t (S.Q x f)
  simp only [he, ← S.far_pair f x y (S.retained x hy)]
  exact sum_piece_pair p (S.label x) (S.Q x f) (S.site y (S.Q x f))

lemma child_supported {D : Set Ω} (hQ : ∀ x g, supported D g → supported D (S.Q x g))
    {f : Ω → ℝ} (hf : supported D f) (x : V) (t : T) :
    supported {i | i ∈ D ∧ S.label x i = t} (S.child x t f) :=
  piece_supported _ _ (hQ x f hf)

variable [Fintype V]

lemma A_symm (f g : Ω → ℝ) : pair p f (S.A g) = pair p (S.A f) g := by
  symm
  rw [A, LinearMap.sum_apply, LinearMap.sum_apply, pair_sum_l, pair_sum_r]
  exact Finset.sum_congr rfl fun x _ => S.site_symm x f g

lemma A_nonneg (hp : ∀ i, 0 < p i) (f : Ω → ℝ) : 0 ≤ pair p f (S.A f) := by
  rw [A, LinearMap.sum_apply, pair_sum_r]
  exact Finset.sum_nonneg fun x _ => S.site_nonneg hp x f

lemma flow_A (f : Ω → ℝ) : flow p f (S.A f) = ∑ x, flow p f (S.site x f) := by
  rw [A, LinearMap.sum_apply, flow_sum_r]

lemma sum_mass (f : Ω → ℝ) : (∑ x, mass p (S.Q x f)) = pair p f (S.A f) := by
  simp only [S.site_mass, A, LinearMap.sum_apply, pair_sum_r]

lemma far_sum (f : Ω → ℝ) :
    (∑ x, ∑ y ∈ S.F x, pair p (S.site x f) (S.site y f)) =
    mass p (S.A f) - S.B f := by
  rw [eq_sub_iff_add_eq, ← pair_self, A, LinearMap.sum_apply, pair_sum_l,
    B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pair_sum_r]
  exact Finset.sum_add_sum_compl (S.F x) _

lemma A_supported {D : Set Ω} (hQ : ∀ x g, supported D g → supported D (S.Q x g))
    {f : Ω → ℝ} (hf : supported D f) : supported D (S.A f) := by
  intro i hi
  rw [A, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun x _ => hQ x _ (hQ x f hf) i hi

variable [Fintype T]

theorem child_energy (hp : ∀ i, 0 < p i) (f : Ω → ℝ) :
    (∑ x, ∑ t, pair p (S.child x t f) (S.A' x (S.child x t f))) ≤
    mass p (S.A f) - S.B f := by
  rw [← S.far_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [S.child_cost]
  refine Finset.sum_le_sum_of_subset_of_nonneg (S.retained x) fun y hy _ => ?_
  rw [← S.far_pair f x y hy]
  exact S.site_nonneg hp y _

theorem child_mass (f : Ω → ℝ) :
    (∑ x, ∑ t, mass p (S.child x t f)) = pair p f (S.A f) := by
  simp only [child, sum_piece_mass, S.sum_mass]

theorem child_entropy (hp : ∀ i, 0 < p i) (f : Ω → ℝ) :
    (∑ x, entropy p (S.Q x f)) ≤ ∑ x, ∑ t, entropy p (S.child x t f) :=
  Finset.sum_le_sum fun x _ => entropy_le_pieces hp (S.label x) (S.Q x f)

/-- Summing the inductive bounds requires a sign condition only on the
coefficient of energy. No positivity of individual near pairs is needed. -/
theorem child_bound (hp : ∀ i, 0 < p i) {M L : ℝ} (hM : 0 ≤ M) (f : Ω → ℝ)
    (hb : ∀ x t, entropy p (S.child x t f) ≤
      M * pair p (S.child x t f) (S.A' x (S.child x t f)) + L * mass p (S.child x t f)) :
    (∑ x, entropy p (S.Q x f)) ≤
    M * (mass p (S.A f) - S.B f) + L * pair p f (S.A f) := by
  have h := (S.child_entropy hp f).trans (Finset.sum_le_sum fun x _ =>
     Finset.sum_le_sum fun t _ => hb x t)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S.child_mass] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (S.child_energy hp f) hM) le_rfl)

theorem sum_child_bounds (hp : ∀ i, 0 < p i) {D : Set Ω} {M L : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ x g, supported D g → supported D (S.Q x g))
    (hb : ∀ x t, bound p {i | i ∈ D ∧ S.label x i = t} (S.A' x) M L)
    {f : Ω → ℝ} (hf : supported D f) :
    (∑ x, entropy p (S.Q x f)) ≤
    M * (mass p (S.A f) - S.B f) + L * pair p f (S.A f) :=
  S.child_bound hp hM f fun x t => hb x t _ (S.child_supported hQ hf x t)

#print axioms A_symm
#print axioms child_mass
#print axioms child_energy
#print axioms child_entropy
#print axioms sum_child_bounds
end FarSystem
end Flags.Secant
