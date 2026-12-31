module
public import Pinned106
public import GrowSignPoint102v103
public import ListCap106

@[expose] public section

/-! The lower test uses only a frame on the free graph.
At each pinning, the required mass ratio is the marginal probability
of the current colour. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Pins50 Moment50 Transport50
open Flags.Secant.Adaptive PaperB.Fibres
namespace HighCutoff106
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {K ℓ κ : ℝ} {h : ℕ} {U : Finset V}
set_option maxHeartbeats 1200000

theorem lower
    (F : High105.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ)
    (hU : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2) (hκ : 10000 ≤ κ)
    (conf : ∀ (i : G.State C) (g : Space G U i → ℝ),
      -(10 * √(exp ℓ)) * ((1/(κ*ℓ)) * Rates49.energy (κ*ℓ) g) ≤ conflict (κ*ℓ) g) :
    Fibre.lower G.uniform (G.siteLaw C (κ*ℓ)) U (G.pin U)
      (weights G U (Fintype.card C) ℓ) (20 * √(exp ℓ)/(κ*ℓ)) := by
  intro a hp f
  obtain ⟨i,hi⟩ : ∃ i : G.State C, G.pin U i = a := by
    by_contra! h
    simp [fibreMass,h] at hp
  subst a
  let w := weights G U (Fintype.card C) ℓ
  have hban := Pins50.bans G U i hU hh (by linarith only [F.min])
  have H : High105.Frame (Pins50.free G U) (Pins50.lists G U i) ℓ K :=
    High105.subgraph F (Pins50.sub G U)
      (fun x => le_trans (le_add_of_nonneg_right zero_le_one) (hban x))
  have hw : Square50.Weights (free G U) w := HighWeights106.actual H (Pins50.sub G U)
  let g := pull U i f
  have hb := HighBound106.smaller H htop hκ hw g (show (0:ℝ) ≤ 1/64 by norm_num)
  have he : conflict (κ*ℓ) g ≤ Forms50.weighted (κ*ℓ) g w := by
    unfold squareBound at hb
    linarith only [hb, diag_nn (κ*ℓ) g]
  have hd := (conf i g).trans he
  unfold g at hd
  rw [energy_eq, weighted_eq] at hd
  have hn : (0:ℝ) < Fintype.card (Space G U i) := by
    have e : Nonempty (Space G U i) :=
      ⟨Pins50.lift G U i ⟨i,rfl⟩ (fun v => i.val v)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  refine le_trans (le_of_eq ?_) hd
  ring
end HighCutoff106
#print axioms HighCutoff106.lower

open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem controls106 {u b c δ R : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (hmarg : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (s : G.State C) (x : V), x ∈ U → (1/2:ℝ)^d / Fintype.card C ≤
        (((G.fixed Uᶜ s).filter (fun a => a.val x = s.val x)).card:ℝ)/(G.fixed Uᶜ s).card)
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
  have cond : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      exp (-b) * fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) ≤
        fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i) := by
    intro W _ hsize x hx hcl i
    have hu : (W.erase x).card ≤ 2*m*(J-1) := (card_le_card (erase_subset x W)).trans hsize
    have hm₀ := hmarg (W.erase x)ᶜ (by rwa [compl_compl]) (by rwa [compl_compl]) i x
      (mem_compl.mpr (notMem_erase x W))
    rw [compl_compl] at hm₀
    have hf : ((G.fixed (W.erase x) i).filter fun a => a.val x = i.val x) = G.fixed W i := by
      ext a
      simp only [fixed,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨he,ha⟩ y hy
        by_cases hyx : y = x
        · exact hyx.symm ▸ ha
        exact he y (mem_erase.mpr ⟨hyx,hy⟩)
      · exact fun ha => ⟨fun y hy => ha y (mem_of_mem_erase hy),ha x hx⟩
    rw [hf] at hm₀
    have hp : 0 < ((G.fixed (W.erase x) i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,by simp [Network.fixed]⟩)
    rw [G.mass_fixed, G.mass_fixed, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp (hfloor.trans hm₀)) (by positivity)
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
#print axioms PaperB.Network.controls106
