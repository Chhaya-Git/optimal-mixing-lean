module
public import Graph50

@[expose] public section

/-! Conditional mixing with a real penalty constant supplied on each fibre.
The sharp high-energy inequality needs the extra information that these
are ordinary colourings. In the rest of the reduction no concrete choice
of the penalty is required. -/
noncomputable section
open scoped Classical
open Real Finset PaperB.Fibres
namespace Flags.Secant.Adaptive
open Chain Walk
variable {Ω T V ι : Type*} [Fintype Ω] {p : Ω → ℝ} {X : V → Update Ω T}
  {N : V → Finset V} {m : ℕ} {c δ R : ℝ}
  {U : Finset V} {pin : Ω → ι} {w : V → V → ℝ}
namespace Fibre
def lower (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V)
    (pin : Ω → ι) (w : V → V → ℝ) (R : ℝ) : Prop :=
  ∀ a, 0 < fibreMass pin p a → ∀ f,
    -(R * fibreMean pin p a (energyAt p X U f)) ≤ fibreMean pin p a (weightAt p X U w f)

theorem moment_of_lower [Fintype ι] (hp : ∀ i, 0 < p i) (hc : 0 < c)
    (hd : 0 < δ) (hR : 0 ≤ R) (hpin : compatible X U pin)
    (hw : feasible N U m w) (hlow : lowTest p X U pin w c δ)
    (h : lower p X U pin w R) :
    moment p X N U m c ((R + c)/δ) := by
  intro f
  refine ⟨w, hw, ?_⟩
  rw [← weight_total]
  refine PaperB.Fibres.partition pin (E := energyAt p X U) (Q := squareAt p X U)
    (B := weightAt p X U w) hc.le hR hd (fun i => (hp i).le)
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
  · exact fun a ha => h a ha f

end Fibre
end Flags.Secant.Adaptive

open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_controls {ℓ K u b c δ R : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (tail : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, Stationary45.empirical (Free45.cut G (W.erase x))
        (Free45.lists G W x i S) ℓ)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hR : 0 ≤ R)
    (tests : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∃ w, feasible G.near U m w ∧
        Fibre.lowTest G.uniform (G.siteLaw C u) U (G.pin U) w c δ ∧
        Fibre.lower G.uniform (G.siteLaw C u) U (G.pin U) w R) :
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+((R+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C u) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C u x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) :=
by
  obtain ⟨bil, sq⟩ := Centred45.both G (exp ℓ) (exp_pos _).le
    (fun x => by rw [reg, hℓ]) spec
  have cond := G.cond_of_short (m := m) (J := J) (h := h)
    (fun x => (reg x).le) hfloor
    (fun W hw wsize x hx hcx i S hS y hy _ =>
      Stationary45.pinned hn bil sq F hhℓ W x hcx i S hS
        (tail W hw wsize x hx hcx i S hS) y (mem_sdiff.mp hy).2)
  have hB : 0 < Fintype.card V * log (Fintype.card C) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (log_pos (by exact_mod_cast hq))
  have rem : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      W.Nonempty → ∃ x ∈ W, sparseClosed G.nb h (W.erase x) := by
    intro W hw hsize hn
    exact hw.remove (hs W (hsize.trans (by gcongr; norm_num)) hn)
  have empty : sparseClosed G.nb h ∅ := by intro x _; simpa using hh
  have hsize : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → 2 * G.edges W ≤ h * W.card := by
    intro W hw
    by_cases he : W = ∅
    · simp [he, edges, incid]
    exact (Nat.mul_div_le _ _).trans (hs W hw (nonempty_iff_ne_empty.mpr he)).le
  obtain ⟨he',hs',hg'⟩ := scaled_count G.edges (sparseClosed G.nb h) hh
    (4*m*(J-1)) G.edges_mono hsize (fun _ hne _ => G.gain hne)
  have hr : 0 ≤ (R+c)/δ := by positivity
  have app := consequences G.uniform_sum (fun W => 4 * G.edges W / h)
    (sparseClosed G.nb h) G.uniform_pos (G.commute (C := C) u) hJ hB hb hc hr G.atom hm
    he' empty hs' hg' hscale
  suffices full : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      moment G.uniform (G.siteLaw C u) G.near U m c ((R+c)/δ) by
    specialize app (by
      intro U hU sz i
      have con : ∀ i j : G.State C, G.pin U i = G.pin U j →
          Relation.ReflTransGen (Chain.edge (G.siteLaw C u) U) i j := by
        rw [G.edge_eq]
        exact conn U hU sz
      have hm0 := mass_of_successive_pins G.pin G.uniform_sum _ _ (by
        intro i j; apply G.pin_eq.mpr; simp) rem cond U hU sz i
      refine hm0.trans (sum_le_sum fun j _ => ?_)
      by_cases hv : G.pin U i = G.pin U j
      · simp [hv.symm, con i j hv]
      · simp only [ite_eq_right (Ne.symm hv)]
        split
        · exact (G.uniform_pos j).le
        · exact le_rfl) full (G.amp_bound u)
    simpa only [Walk.transition, G.step_eq] using app
  intro U hU sz
  obtain ⟨w, hw, hl, hcr⟩ := tests U hU sz
  exact Fibre.moment_of_lower G.uniform_pos hc hd hR (G.compatible u U) hw hl hcr

end PaperB.Network
#print axioms PaperB.Network.colouring_of_controls
