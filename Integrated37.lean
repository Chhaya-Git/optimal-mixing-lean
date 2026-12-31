module
public import Threshold35
public import Fibres37

@[expose] public section

/-! # Fibrewise low-energy tests imply entropy decay and pointwise mixing

Integration of §§1–4 in the finite-state setting of Threshold35.
The prescription map for each active set must be constant on every active
update fibre. One feasible weight matrix for the active set must work for
every positive-mass prescription and every unit-energy function satisfying
the cutoff on that prescription. The cutoff parameter δ means δ_* n.

The stochastic graph estimates, connectivity/mass, and the low-energy
test are still hypotheses. There is no global low-energy hypothesis. -/

noncomputable section
open scoped Classical
open Finset Real PaperB.Fibres
namespace Flags.Secant.Adaptive

open Chain

variable {Ω T V ι : Type*} [Fintype Ω] {p : Ω → ℝ} {X : V → Update Ω T}
  {N : V → Finset V} {D h m J : ℕ} {c δ b B : ℝ}
  {U : Finset V} {pin : Ω → ι} {w : V → V → ℝ}

namespace Fibre

/-- Every active update leaves the prescription unchanged. -/
def compatible (X : V → Update Ω T) (U : Finset V) (pin : Ω → ι) : Prop :=
  ∀ x ∈ U, ∀ i j, (X x).label i = (X x).label j → pin i = pin j

def energyAt (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V) (f : Ω → ℝ) (i : Ω) :=
  f i * gen p X U f i

def squareAt (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V) (f : Ω → ℝ) (i : Ω) :=
  (gen p X U f i)^2

def weightAt (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V) (w : V → V → ℝ)
    (f : Ω → ℝ) (i : Ω) :=
  ∑ x ∈ U, ∑ y ∈ U, w x y * ((X x).site p f i * (X y).site p f i)

lemma weight_total (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V) (w : V → V → ℝ)
    (f : Ω → ℝ) :
    (∑ i, p i * weightAt p X U w f i) = weighted p X U w f := by
  simp only [weightAt, weighted, pair, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
  ring

lemma scale_energy (t : ℝ) (f : Ω → ℝ) (i : Ω) :
    energyAt p X U (t • f) i = t ^ 2 * energyAt p X U f i := by
  simp only [energyAt, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma scale_square (t : ℝ) (f : Ω → ℝ) (i : Ω) :
    squareAt p X U (t • f) i = t ^ 2 * squareAt p X U f i := by
  simp only [squareAt, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow]

lemma scale_weight (t : ℝ) (f : Ω → ℝ) (i : Ω) :
    weightAt p X U w (t • f) i = t ^ 2 * weightAt p X U w f i := by
  simp only [weightAt, map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

/-- Zero extension from one prescription. -/
def mask (pin : Ω → ι) (a : ι) (f : Ω → ℝ) (i : Ω) :=
  if pin i = a then f i else 0

lemma site_mask (hp : ∀ i, 0 < p i) (hc : compatible X U pin) {x : V} (hx : x ∈ U)
    (a : ι) (f : Ω → ℝ) (i : Ω) :
    (X x).site p (mask pin a f) i = mask pin a ((X x).site p f) i := by
  have avg : (X x).avg p (mask pin a f) i =
      if pin i = a then (X x).avg p f i else 0 := by
    by_cases hi : pin i = a
    · rw [ite_eq_left hi]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : (X x).label i = (X x).label j
      · simp [mask, ← hc x hx i j hj, hi]
      · simp [Update.w, hj]
    · rw [ite_eq_right hi]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : (X x).label i = (X x).label j
      · simp [mask, ← hc x hx i j hj, hi]
      · simp [Update.w, hj]
  rw [(X x).site_apply p hp, avg]
  by_cases hi : pin i = a <;> simp [mask, hi, (X x).site_apply p hp]

lemma gen_mask (hp : ∀ i, 0 < p i) (hc : compatible X U pin)
    (a : ι) (f : Ω → ℝ) (i : Ω) :
    gen p X U (mask pin a f) i = mask pin a (gen p X U f) i := by
  change _ = if pin i = a then gen p X U f i else 0
  simp only [gen, LinearMap.sum_apply, Finset.sum_apply]
  by_cases hi : pin i = a
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun x hx => ?_
    simp [site_mask hp hc hx, mask, hi]
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun x hx => ?_
    simp [site_mask hp hc hx, mask, hi]

lemma weighted_mask (hp : ∀ i, 0 < p i) (hc : compatible X U pin)
    (a : ι) (f : Ω → ℝ) (i : Ω) :
    weightAt p X U w (mask pin a f) i = mask pin a (weightAt p X U w f) i := by
  unfold weightAt
  change _ = if pin i = a then _ else _
  by_cases hi : pin i = a
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp [site_mask hp hc hx, site_mask hp hc hy, mask, hi]
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    simp [site_mask hp hc hx, mask, hi]

lemma mean_times_mass {a : ι} (ha : 0 < fibreMass pin p a) (z : Ω → ℝ) :
    fibreMass pin p a * fibreMean pin p a z = ∑ i, p i * mask pin a z i := by
  rw [fibreMean, mul_div_cancel₀ _ ha.ne']
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : pin i = a <;> simp [mask, hi]

lemma energy_mask (hp : ∀ i, 0 < p i) (hc : compatible X U pin)
    {a : ι} (ha : 0 < fibreMass pin p a) (f : Ω → ℝ) :
    fibreMass pin p a * fibreMean pin p a (energyAt p X U f) =
      pair p (mask pin a f) (gen p X U (mask pin a f)) := by
  rw [mean_times_mass ha, pair]
  refine sum_congr rfl fun i _ => ?_
  rw [gen_mask hp hc]
  by_cases hi : pin i = a <;> simp [mask, energyAt, hi]

lemma weight_mask (hp : ∀ i, 0 < p i) (hc : compatible X U pin)
    {a : ι} (ha : 0 < fibreMass pin p a) (f : Ω → ℝ) :
    fibreMass pin p a * fibreMean pin p a (weightAt p X U w f) =
      weighted p X U w (mask pin a f) := by
  rw [mean_times_mass ha, ← weight_total]
  simp only [weighted_mask hp hc]

/-- The same matrix w works for every assignment of prescribed values.
The functions are defined globally but only their values on the given
fibre affect the test, by compatibility with the active updates. -/
def lowTest (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V)
    (pin : Ω → ι) (w : V → V → ℝ) (c δ : ℝ) : Prop :=
  ∀ a, 0 < fibreMass pin p a → ∀ f,
    fibreMean pin p a (energyAt p X U f) = 1 →
    fibreMean pin p a (squareAt p X U f) ≤ δ →
    c ≤ fibreMean pin p a (weightAt p X U w f)

theorem moment_of_fibres [Fintype ι]
    (hp : ∀ i, 0 < p i) (ha : localComm p X N) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (hN : ∀ x, (N x).card ≤ D) (hsym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (hc : 0 < c) (hd : 0 < δ) (hpin : compatible X U pin)
    (hw : feasible N U m w) (hlow : lowTest p X U pin w c δ) :
    moment p X N U m c (((D : ℝ) + c)/δ) := by
  intro f
  refine ⟨w, hw, ?_⟩
  rw [← weight_total]
  refine PaperB.Fibres.partition pin (E := energyAt p X U) (Q := squareAt p X U)
    (B := weightAt p X U w) hc.le (Nat.cast_nonneg D) hd (fun i => (hp i).le)
    scale_energy scale_square scale_weight hlow f ?_ ?_ ?_
  · intro a hpos
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero, energy_mask hp hpin hpos]
    exact gen_nn p X U hp _
  · intro a hpos
    refine div_nonneg (sum_nonneg fun i _ => ?_) hpos.le
    split
    · exact mul_nonneg (hp i).le (sq_nonneg _)
    · exact le_rfl
  · intro a hpos
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_neg, mul_left_comm _ (D : ℝ), energy_mask hp hpin hpos,
      weight_mask hp hpin hpos]
    exact weighted_lower U _ hp hr ha hN hsym hw

end Fibre

open Walk
variable [Fintype V]

/-- A vertex outside a closed set has fewer than h neighbours in it.
The neighbourhood here is the ordinary graph neighbourhood, distinct
from the compulsory update neighbourhood, which contains the site. -/
def sparseClosed (adj : V → Finset V) (h : ℕ) (W : Finset V) : Prop :=
  ∀ y ∉ W, ((adj y) ∩ W).card < h

omit [Fintype V] in
lemma sparseClosed.remove {adj : V → Finset V} {W : Finset V}
    (hw : sparseClosed adj h W)
    (strict : (∑ x ∈ W, ((adj x) ∩ W).card) < h * W.card) :
    ∃ x ∈ W, sparseClosed adj h (W.erase x) := by
  have small : ∃ x ∈ W, ((adj x) ∩ W).card < h := by
    by_contra! hn
    apply strict.not_ge
    have hsum := sum_le_sum hn
    simpa [Nat.mul_comm] using hsum
  obtain ⟨x,hx,hd⟩ := small
  refine ⟨x,hx,?_⟩
  intro y hy
  have hle : ((adj y) ∩ W.erase x).card ≤ ((adj y) ∩ W).card := by
    exact card_le_card fun z hz => mem_inter.mpr
      ⟨(mem_inter.mp hz).1, erase_subset _ _ (mem_inter.mp hz).2⟩
  refine lt_of_le_of_lt hle ?_
  by_cases eq : y = x
  · exact eq.symm ▸ hd
  · exact hw y (fun h => hy (mem_erase.mpr ⟨eq,h⟩))

/-- Each nonempty closed set admits deletion of one vertex preserving
closure. In §4 this follows from the strict small-set sparsity bound.
A lower bound on the conditional probability of each prescribed colour
then gives the mass hypothesis of fibreConsequences by multiplication.
Here pin is indexed by the active set, so W is its complement. -/
theorem mass_of_successive_pins (pin : Finset V → Ω → ι)
    (hsum : ∑ i, p i = 1) (closed : Finset V → Prop) (cap : ℕ)
    (base : ∀ i j, pin univ i = pin univ j)
    (remove : ∀ W : Finset V, closed W → W.card ≤ cap → W.Nonempty →
      ∃ x ∈ W, closed (W.erase x))
    (cond : ∀ W : Finset V, closed W → W.card ≤ cap → ∀ x ∈ W,
      closed (W.erase x) → ∀ i,
      exp (-b) * fibreMass (pin (W.erase x)ᶜ) p (pin (W.erase x)ᶜ i) ≤
      fibreMass (pin Wᶜ) p (pin Wᶜ i))
    (U : Finset V) (hU : closed Uᶜ) (size : Uᶜ.card ≤ cap) (i : Ω) :
    exp (-(b * Uᶜ.card)) ≤ fibreMass (pin U) p (pin U i) := by
  have floor : ∀ W : Finset V, closed W → W.card ≤ cap →
      exp (-(b * W.card)) ≤ fibreMass (pin Wᶜ) p (pin Wᶜ i) := by
    intro W
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      intro cl sz
      by_cases he : W = ∅
      · subst W
        simp [fibreMass, fun j => base j i, hsum]
      obtain ⟨x,hx,hcl⟩ := remove W cl sz (Finset.nonempty_iff_ne_empty.mpr he)
      have hc := Finset.card_erase_add_one hx
      have hind := ih (W.erase x) (erase_ssubset hx) hcl (by omega)
      refine le_trans ?_ (cond W cl sz x hx hcl i)
      have hid : exp (-(b * W.card)) = exp (-b) * exp (-(b * (W.erase x).card)) := by
        rw [← exp_add, ← hc, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hind (exp_pos _).le
  simpa only [compl_compl] using floor Uᶜ hU size

/-- Global log-Sobolev, tensorisation, entropy decay and pointwise bounds
from tests on individual prescriptions. For each tested set, the supplied
partition has connected fibres of adequate mass and respects all active
update labels. Only the normalised low-energy test is required of the
three conditional forms. -/
theorem fibreConsequences [Nonempty V] [Fintype ι] (pin : Finset V → Ω → ι)
    (hsum : ∑ i, p i = 1) (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 < B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 < h) (hd : 0 < δ)
    (hN : ∀ x, (N x).card ≤ D) (hsym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hm : 0 < m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → 2 * e W ≤ h * W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + h)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B)
    (hk : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      (∀ i j, pin U i = pin U j → Relation.ReflTransGen (edge X U) i j) ∧
      (∀ i, exp (-(b * Uᶜ.card)) ≤ fibreMass (pin U) p (pin U i)))
    (hlocal : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      Fibre.compatible X U (pin U) ∧
      ∃ w, feasible N U m w ∧ Fibre.lowTest p X U (pin U) w c δ)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    :
    let C := (B/J+2)*(1+((D+c)/δ)*J)/c
    (∀ f, entropy p f ≤ C * localVariance p X f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent p g ≤ C * ∑ x, tot p ((X x).conditionalEnt p g)) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent p ((Walk.step p X)^[t] g) ≤
       exp (-(t:ℝ)/(C*Fintype.card V)) * ent p g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, C*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y, |transition p X t x y / p y - 1| ≤ η) := by
  obtain ⟨he',hs',hg'⟩ := scaled_count e closed hh (4*m*(J-1)) he hs hg
  have hpos : 0 ≤ ((D : ℝ)+c)/δ := by positivity
  refine consequences hsum (fun W => 4 * e W / h) closed hp ha hJ hB hb hc hpos
    hatom hm he' h0 hs' hg' hscale ?_ ?_ hr
  · intro U hcl hsize i
    obtain ⟨conn,hmass⟩ := hk U hcl hsize
    refine (hmass i).trans (sum_le_sum fun j _ => ?_)
    by_cases hv : pin U i = pin U j
    · simp [hv.symm, conn i j hv]
    · simp only [ite_eq_right (Ne.symm hv)]
      split
      · exact (hp j).le
      · exact le_rfl
  · intro U hcl hsize
    obtain ⟨hpin,w,hw,low⟩ := hlocal U hcl hsize
    exact Fibre.moment_of_fibres hp ha hr hN hsym hc hd hpin hw low

#print axioms sparseClosed.remove
#print axioms mass_of_successive_pins
#print axioms Fibre.moment_of_fibres
#print axioms fibreConsequences

end Flags.Secant.Adaptive
