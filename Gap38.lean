module
public import Applied38

@[expose] public section

/-! A Poincaré bound from the same second-moment test. We invert the
generator on the mean-zero subspace by adding the projection on constants.
This argument does not require diagonalisation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Flags.Secant.Adaptive
open Chain
variable {Ω T V : Type*} [Fintype Ω] [Fintype V] {p : Ω → ℝ} {X : V → Update Ω T}

lemma gen_zeroMean (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (f : Ω → ℝ) :
    tot p (gen p X univ f) = 0 := by
  have he : gen p X univ (fun _ => 1) = 0 := by
    rw [gen, LinearMap.sum_apply]
    apply sum_eq_zero
    intro x _
    have h : (X x).Q p (fun _ => 1) = 0 := by
      ext i
      rw [Update.Q_apply, (X x).fixed p hp _ (fun _ _ _ => rfl)]
      simp
    simp [Update.site, h]
  have h := gen_symm p X univ (fun _ => 1) f
  rw [he] at h
  simpa [pair, tot] using h

def invertibleGen (p : Ω → ℝ) (X : V → Update Ω T) : Op Ω where
  toFun g i := gen p X univ g i + tot p g
  map_add' := by
    intro g h
    ext i
    simp only [map_add, Pi.add_apply, tot, mul_add, sum_add_distrib]
    ring
  map_smul' := by
    intro a g
    ext i
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, tot]
    rw [mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

lemma gen_range (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (conn : ∀ i j, Relation.ReflTransGen (edge X univ) i j)
    (f : Ω → ℝ) (hf : tot p f = 0) : ∃ g, gen p X univ g = f := by
  have reduce (g : Ω → ℝ) (hg : tot p (invertibleGen p X g) = 0) :
      tot p g = 0 ∧ invertibleGen p X g = gen p X univ g := by
    have hm : tot p g = 0 := by
      change (∑ i, p i * (gen p X univ g i + tot p g)) = 0 at hg
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul] at hg
      change tot p (gen p X univ g) + tot p g = 0 at hg
      rwa [gen_zeroMean hp, zero_add] at hg
    exact ⟨hm,funext fun i => by change gen p X univ g i + tot p g = _; rw [hm, add_zero]⟩
  have inj : Function.Injective (invertibleGen p X) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    obtain ⟨hmg,hgen⟩ := reduce g (by simp [hg, tot])
    have he : pair p g (gen p X univ g) ≤ 0 := by simp [← hgen, hg, pair]
    have hconst := const_edge p X univ hp g he
    funext i
    have hall (j : Ω) : g j = g i := eq_of_reachable hconst (conn j i)
    change (∑ j, p j * g j) = 0 at hmg
    conv_lhs at hmg =>
      arg 2
      ext j
      rw [hall j]
    rwa [← sum_mul, hs, one_mul] at hmg
  obtain ⟨g,hg⟩ := (LinearMap.injective_iff_surjective.mp inj) f
  exact ⟨g, (reduce g (hg.symm ▸ hf)).2.symm.trans hg⟩

lemma upper (hp : ∀ i, 0 < p i) {N : V → Finset V}
    (ha : localComm p X N) (f : Ω → ℝ) :
    nearby p X univ N f ≤ mass p (gen p X univ f) := by
  rw [← sub_nonneg, ← far_sum]
  apply sum_nonneg
  intro x _
  refine le_trans (gen_nn p X ∅ hp _) (retained p X univ N hp ha x f (empty_subset _))

/-- On the orthogonal complement of constants choose A g = f. Apply the
moment estimate to g and positivity of the form to f - r g. -/
theorem gap_of_moment [Nonempty V] {N : V → Finset V} {m : ℕ} {c h : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (ha : localComm p X N)
    (conn : ∀ i j, Relation.ReflTransGen (edge X univ) i j)
    (hc : 0 < c) (hh : 0 ≤ h) (hm : moment p X N univ m c h) :
    Walk.Accuracy.gap p X (c/(1+h)) := by
  intro f hf
  obtain ⟨g,hg⟩ := gen_range hp hs conn f hf
  obtain ⟨w,hw,hg'⟩ := hm g
  obtain ⟨N',_,ha',hw'⟩ := rounded hp ha hw g
  have hu := hw'.trans (upper hp ha' g)
  let r := c/(1+h)
  have hr : 0 < r := by unfold r; positivity
  have hb : r * pair p g (gen p X univ g) ≤ mass p f := by
    rw [← hg, show r = c/(1+h) by rfl, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+h)]
    linarith only [hu,hg']
  have he : 0 ≤ pair p (f-r • g) (gen p X univ (f-r • g)) := gen_nn p X univ hp _
  have hfg : pair p g (gen p X univ f) = mass p f := by
    rw [gen_symm, hg, pair_self]
  have hid : pair p (f-r • g) (gen p X univ (f-r • g)) =
      pair p f (gen p X univ f) - r * (pair p g (gen p X univ f) +
        pair p f (gen p X univ g)) + r^2 * pair p g (gen p X univ g) := by
    rw [map_sub, map_smul]
    simp only [pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hid, hfg, show pair p f (gen p X univ g) = mass p f by rw [hg, pair_self]] at he
  change r * mass p f ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left hb hr.le]

#print axioms gap_of_moment
end Flags.Secant.Adaptive

open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace PaperB.Network
variable {V C : Type*} (G : Network V)

variable [Fintype V] [Fintype C]

variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

/-- Pointwise relative accuracy. The same hypotheses as in colouring
yield a gap as well as the entropy estimate. Only the second part of
the running time depends on the requested accuracy. -/
theorem pointwise {u b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (deg : ∀ x, (G.nb x).card ≤ d)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (cond : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      exp (-b) * fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) ≤
        fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i))
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (tests : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∃ w, feasible G.near U m w ∧
        Fibre.lowTest G.uniform (G.siteLaw C u) U (G.pin U) w c δ) :
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+(((↑(d+1 : ℕ) : ℝ)+c)/δ)*J)/c
    let r := c/(1+((↑(d+1 : ℕ) : ℝ)+c)/δ)
    Walk.Accuracy.gap G.uniform (G.siteLaw C u) r ∧
    ∀ η : ℝ, 0 < η → ∀ k j t : ℕ,
      L * Fintype.card V * log (B / log (1+1/2)) ≤ (k:ℝ) →
      Fintype.card V * log (1/η) / r ≤ (j:ℝ) → 4*k+j ≤ t →
      ∀ x y : G.State C,
        |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η := by
  have hN : ∀ x, (G.near x).card ≤ d+1 :=
    fun x => (card_insert_le _ _).trans (Nat.add_le_add_right (deg x) _)
  have hsym : ∀ x y, y ∈ G.near x ↔ x ∈ G.near y := by
    intro x y
    simp only [near, mem_insert, eq_comm (a := y) (b := x), G.sym x y]
  have empty : sparseClosed G.nb h ∅ := by intro x _; simpa using hh
  have hcl : sparseClosed G.nb h (univ : Finset V)ᶜ := by simpa using empty
  have sz : (univ : Finset V)ᶜ.card ≤ 2*m*(J-1) := by simp
  obtain ⟨w,hw,hl⟩ := tests univ hcl sz
  have hconn : ∀ i j : G.State C, Relation.ReflTransGen (Chain.edge (G.siteLaw C u) univ) i j := by
    rw [G.edge_eq]
    intro i j
    exact conn univ hcl sz i j (G.pin_eq.mpr (by simp))
  have htest := Fibre.moment_of_fibres G.uniform_pos (G.commute u) (G.amp_bound u)
    hN hsym hc hd (G.compatible u univ) hw hl
  have hgap := gap_of_moment G.uniform_pos G.uniform_sum (G.commute u) hconn
    hc (by positivity) htest
  refine ⟨hgap, ?_⟩
  intro η hη k j t hk hj ht x y
  have hlog : 0 < log (Fintype.card C) := log_pos (by exact_mod_cast hq)
  have hls := (G.colouring hq hJ hm hh hb hc hd deg hs hscale cond conn tests).1
  have app := Walk.Accuracy.from_entropy_and_gap G.uniform_pos G.uniform_sum
    (G.amp_bound u) hgap (by positivity) (by positivity) hls (by positivity)
    G.atom hη hk hj ht x y
  simpa only [Walk.transition, G.step_eq] using app

#print axioms pointwise
end PaperB.Network
