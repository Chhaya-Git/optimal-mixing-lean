module
public import Colours38

@[expose] public section

/-! Graph bookkeeping for the restricted dynamics. The connectedness of
the prescribed colour spaces, one-colour probability bounds and the
weighted conditional tests remain graph hypotheses. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres

namespace PaperB.Network
variable {V C : Type*} (G : Network V)

/-- Sum of internal degrees, counting each edge twice. -/
def incid (W : Finset V) := ∑ x ∈ W, ((G.nb x) ∩ W).card

lemma incid_mono : Monotone G.incid := by
  intro A B h
  unfold incid
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun _ _ => card_le_card (inter_subset_inter (Subset.refl _) h)

lemma incid_insert {W : Finset V} {x : V} (hx : x ∉ W) :
    G.incid (insert x W) = G.incid W + 2 * ((G.nb x) ∩ W).card := by
  have single (y : V) :
      (G.nb y ∩ insert x W).card = (G.nb y ∩ W).card + if y ∈ G.nb x then 1 else 0 := by
    by_cases hy : y ∈ G.nb x
    · have h := (G.sym x y).mp hy
      rw [ite_eq_left hy, show G.nb y ∩ insert x W = insert x (G.nb y ∩ W) by
        ext z
        by_cases hz : z = x <;> simp [hz, h]]
      exact card_insert_of_notMem (by simp [hx])
    · have h := mt (G.sym x y).mpr hy
      rw [ite_eq_right hy, add_zero, show G.nb y ∩ insert x W = G.nb y ∩ W by
        ext z
        by_cases hz : z = x <;> simp [hz, h]]
  have hs : (∑ y ∈ W, if y ∈ G.nb x then 1 else 0) = (G.nb x ∩ W).card := by
    rw [← sum_filter, filter_mem_eq_inter, Finset.inter_comm]
    simp
  unfold incid
  rw [sum_insert hx, single x, ite_eq_right (G.loopless x)]
  simp_rw [single]
  rw [sum_add_distrib, hs]
  omega

def edges (W : Finset V) := G.incid W / 2

lemma edges_mono : Monotone G.edges :=
  fun _ _ h => Nat.div_le_div_right (G.incid_mono h)

lemma gain {h : ℕ} {W : Finset V} (hn : ¬ sparseClosed G.nb h W) :
    ∃ x ∉ W, G.edges (insert x W) ≥ G.edges W + h := by
  unfold sparseClosed at hn
  push Not at hn
  obtain ⟨x,hx,hd⟩ := hn
  refine ⟨x,hx,?_⟩
  unfold edges
  rw [G.incid_insert hx]
  omega

variable [Fintype V] [Fintype C]

lemma atom [Nonempty C] (i : G.State C) :
    exp (-(Fintype.card V * log (Fintype.card C))) ≤ G.uniform i := by
  have hq : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (Fintype.card (G.State C) : ℝ) ≤ (Fintype.card C : ℝ)^Fintype.card V := by
    exact_mod_cast (Fintype.card_subtype_le G.proper).trans_eq Fintype.card_fun
  have hpos : 0 < (Fintype.card (G.State C) : ℝ) := inv_pos.mp (G.uniform_pos i)
  rw [exp_neg, exp_nat_mul, exp_log hq]
  exact inv_anti₀ hpos hn

variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

/-- The numerical cutoff δ is the full cutoff δ_* n. The amplitude cap u
enters the conditional test. The final chain uses ordinary heat-bath steps. -/
theorem colouring {u b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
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
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C u) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C u x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) := by
  have hB : 0 < Fintype.card V * log (Fintype.card C) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (log_pos (by exact_mod_cast hq))
  have rem : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      W.Nonempty → ∃ x ∈ W, sparseClosed G.nb h (W.erase x) := by
    intro W hw hsize hn
    exact hw.remove (hs W (hsize.trans (by gcongr; norm_num)) hn)
  have hN : ∀ x, (G.near x).card ≤ d+1 :=
    fun x => (card_insert_le _ _).trans (Nat.add_le_add_right (deg x) _)
  have hsym : ∀ x y, y ∈ G.near x ↔ x ∈ G.near y := by
    intro x y
    simp only [near, mem_insert, eq_comm (a := y) (b := x), G.sym x y]
  have empty : sparseClosed G.nb h ∅ := by intro x _; simpa using hh
  have hsize : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → 2 * G.edges W ≤ h * W.card := by
    intro W hw
    by_cases he : W = ∅
    · simp [he, edges, incid]
    exact (Nat.mul_div_le _ _).trans (hs W hw (nonempty_iff_ne_empty.mpr he)).le
  have app := fibreConsequences G.pin G.uniform_sum G.edges (sparseClosed G.nb h)
    G.uniform_pos (G.commute (C := C) u) hJ hB hb hc hh hd hN hsym G.atom hm
    G.edges_mono empty hsize (fun _ hn _ => G.gain hn) hscale
    (fun U hw sz => ⟨by rw [G.edge_eq]; exact conn U hw sz,
      mass_of_successive_pins G.pin G.uniform_sum _ _ (by
        intro i j; apply G.pin_eq.mpr; simp) rem cond U hw sz⟩)
    (fun U hw sz => ⟨G.compatible u U, tests U hw sz⟩) (G.amp_bound u)
  simpa only [Walk.transition, G.step_eq] using app

#print axioms colouring
end PaperB.Network
