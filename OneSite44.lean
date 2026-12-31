module
public import Applied38

@[expose] public section

/-! The one-site lower bound of Finish.tex, proof of Proposition (b),
for the proper colourings of `Colours38`. The pinned set is `W.erase x`
with the state `i`, and `c = i.val x`. Banning `c` at the free neighbours
of `x` one by one, each next neighbour takes `c` with conditional
probability at most `1/4 + 1/4 = 1/2`, by the uniform one-site law and the
short-list hypothesis (lists of fewer than four legal colours have
proportion at most `1/4`). After all bans `c` is legal at `x`, and
recolouring `x` to `c` is at most `q`-to-one. This gives the `cond`
hypothesis of `PaperB.Network.colouring` whenever
`exp (-b) ≤ (1/2)^d / q`. All probabilities are counts, since the
measure is uniform. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]

/-- States agreeing with `i` on the pinned set `W.erase x` whose colour at
every site of `S` differs from `i.val x`. -/
def banned (W : Finset V) (x : V) (i : G.State C) (S : Finset V) : Finset (G.State C) :=
  univ.filter fun s => (∀ y ∈ W.erase x, s.val y = i.val y) ∧ ∀ y ∈ S, s.val y ≠ i.val x

/-- States agreeing with `i` on all of `W`. -/
def fixed (W : Finset V) (i : G.State C) : Finset (G.State C) :=
  univ.filter fun s => ∀ y ∈ W, s.val y = i.val y

/-- Members of `A` with fewer than four legal colours at `y`. -/
def shortList (y : V) (A : Finset (G.State C)) : Finset (G.State C) :=
  A.filter fun s => (G.legal y s).card < 4

/-! ### Fibre masses are counts -/

lemma mass_eq (U : Finset V) (i : G.State C) :
    fibreMass (G.pin U) G.uniform (G.pin U i) =
      ((univ.filter fun s : G.State C => ∀ y ∉ U, s.val y = i.val y).card : ℝ) *
        (Fintype.card (G.State C) : ℝ)⁻¹ := by
  simp only [fibreMass, G.pin_eq, uniform]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma mass_erase (W : Finset V) (x : V) (i : G.State C) :
    fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) =
      ((G.banned W x i ∅).card : ℝ) * (Fintype.card (G.State C) : ℝ)⁻¹ := by
  rw [G.mass_eq]
  congr 3
  ext s
  simp [banned]

lemma mass_fixed (W : Finset V) (i : G.State C) :
    fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i) =
      ((G.fixed W i).card : ℝ) * (Fintype.card (G.State C) : ℝ)⁻¹ := by
  rw [G.mass_eq]
  congr 3
  ext s
  simp [fixed]

/-! ### The true one-site conditional law -/

/-- Averaging over the `{y}`-fibre preserves sums over any event that only
depends on the colours off `y`. This is the uniform one-site law. -/
lemma fibre_avg (y : V) {P : G.State C → Prop}
    (hP : ∀ s t, G.pin {y} s = G.pin {y} t → (P s ↔ P t)) (f : G.State C → ℝ) :
    (∑ s, if P s then G.draw y f s else 0) = ∑ s, if P s then f s else 0 := by
  have row : ∀ s, (if P s then G.draw y f s else 0) =
      ∑ t, if G.pin {y} s = G.pin {y} t then
        (if P t then f t / (G.legal y t).card else 0) else 0 := by
    intro s
    by_cases hs : P s
    · rw [ite_eq_left hs, draw, ← G.fibre_sum, div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      by_cases e : G.pin {y} s = G.pin {y} t
      · simp [e, (hP s t e).mp hs, G.outside_list e, div_eq_mul_inv]
      · simp [e]
    · rw [ite_eq_right hs]
      symm
      refine sum_eq_zero fun t _ => ?_
      by_cases e : G.pin {y} s = G.pin {y} t
      · have ht : ¬ P t := fun ht => hs ((hP s t e).mpr ht)
        simp [ht]
      · simp [e]
  have count : ∀ t, (∑ s, if G.pin {y} s = G.pin {y} t then
      (if P t then f t / (G.legal y t).card else 0) else (0:ℝ)) =
      (G.legal y t).card * (if P t then f t / (G.legal y t).card else 0) := by
    intro t
    have h := G.fibre_sum y t (fun _ => if P t then f t / (G.legal y t).card else 0)
    rw [sum_const, nsmul_eq_mul] at h
    rw [← h]
    exact sum_congr rfl fun s _ => by simp only [eq_comm]
  rw [sum_congr rfl fun s _ => row s, sum_comm, sum_congr rfl fun t _ => count t]
  refine sum_congr rfl fun t _ => ?_
  have hL := (G.size_pos y t).ne'
  split_ifs
  · field_simp
  · simp

omit [Fintype V] in
/-- Conditionally on the colours off `y`, the colour `c` has probability
at most `1/|L_y|`, hence at most `1/4` unless the list is short. -/
lemma draw_hit (y : V) (c : C) (s : G.State C) :
    G.draw y (fun t => if t.val y = c then (1:ℝ) else 0) s ≤
      1/4 + if (G.legal y s).card < 4 then 1 else 0 := by
  have num : (∑ a ∈ G.legal y s, if (G.paint y s a).val y = c then (1:ℝ) else 0) ≤ 1 := by
    calc _ = ∑ a ∈ G.legal y s, if a = c then (1:ℝ) else 0 :=
          sum_congr rfl fun a ha => by rw [G.paint_at ha]
      _ ≤ 1 := by rw [sum_ite_eq']; split <;> norm_num
  have hL := G.size_pos y s
  have h1 : (1:ℝ) ≤ (G.legal y s).card := by
    exact_mod_cast card_pos.mpr ⟨_, G.current y s⟩
  calc G.draw y (fun t => if t.val y = c then (1:ℝ) else 0) s ≤ 1 / (G.legal y s).card :=
        div_le_div_of_nonneg_right num hL.le
    _ ≤ _ := by
      split_ifs with h
      · rw [div_le_iff₀ hL]; nlinarith
      · have h4 : (4:ℝ) ≤ (G.legal y s).card := by exact_mod_cast not_lt.mp h
        rw [add_zero]
        exact one_div_le_one_div_of_le (by norm_num) h4

omit [Fintype V] [Fintype C] in
lemma card_filter_real {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p] :
    ((A.filter p).card : ℝ) = ∑ s ∈ A, if p s then (1:ℝ) else 0 := by
  rw [card_filter]
  push_cast
  rfl

omit [Fintype V] [Fintype C] in
/-- The ban constraints do not involve the next site `y`. -/
lemma banned_invariant {W S : Finset V} {x y : V} (i : G.State C)
    (hyW : y ∉ W.erase x) (hyS : y ∉ S) (s t : G.State C) (e : G.pin {y} s = G.pin {y} t) :
    ((∀ z ∈ W.erase x, s.val z = i.val z) ∧ ∀ z ∈ S, s.val z ≠ i.val x) ↔
      ((∀ z ∈ W.erase x, t.val z = i.val z) ∧ ∀ z ∈ S, t.val z ≠ i.val x) := by
  have hne : ∀ {z}, (z ∈ W.erase x ∨ z ∈ S) → s.val z = t.val z := by
    intro z hz
    apply G.agree e
    rintro rfl
    rcases hz with hz | hz
    · exact hyW hz
    · exact hyS hz
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz => (hne (Or.inl hz)).symm.trans (h1 z hz),
      fun z hz => (hne (Or.inr hz)) ▸ h2 z hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz => (hne (Or.inl hz)).trans (h1 z hz),
      fun z hz => (hne (Or.inr hz)).symm ▸ h2 z hz⟩

/-- One-site bound: among compatible states, the next free site `y` has the
colour `c` in at most a quarter of the states plus the short-list states. -/
lemma one_site {W S : Finset V} {x y : V} (i : G.State C)
    (hyW : y ∉ W.erase x) (hyS : y ∉ S) (c : C) :
    (((G.banned W x i S).filter fun s => s.val y = c).card : ℝ) ≤
      (G.banned W x i S).card / 4 + (G.shortList y (G.banned W x i S)).card := by
  rw [shortList, card_filter_real, card_filter_real]
  have avg := G.fibre_avg y (G.banned_invariant i hyW hyS)
    (fun t => if t.val y = c then (1:ℝ) else 0)
  have key : (∑ s ∈ G.banned W x i S, if s.val y = c then (1:ℝ) else 0) =
      ∑ s ∈ G.banned W x i S, G.draw y (fun t => if t.val y = c then (1:ℝ) else 0) s := by
    simp only [banned, sum_filter]
    convert avg.symm
  rw [key]
  calc _ ≤ ∑ s ∈ G.banned W x i S, (1/4 + if (G.legal y s).card < 4 then (1:ℝ) else 0) :=
        sum_le_sum fun s _ => G.draw_hit y c s
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      ring

/-- Under the short-list hypothesis, the next neighbour has the colour with
probability at most `1/2`. -/
lemma next_half {W S : Finset V} {x y : V} (i : G.State C)
    (hyW : y ∉ W.erase x) (hyS : y ∉ S) (c : C)
    (hshort : 4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card) :
    (((G.banned W x i S).filter fun s => s.val y = c).card : ℝ) ≤
      (G.banned W x i S).card / 2 := by
  have h := G.one_site i hyW hyS c
  have hs : (4:ℝ) * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
    exact_mod_cast hshort
  linarith

/-! ### Iterating the bans -/

lemma banned_insert (W S : Finset V) (x y : V) (i : G.State C) :
    G.banned W x i (insert y S) =
      (G.banned W x i S).filter fun s => ¬ s.val y = i.val x := by
  ext s
  simp only [banned, mem_filter, mem_univ, true_and, forall_mem_insert, ne_eq]
  tauto

/-- One more ban keeps at least half of the compatible states. -/
lemma halve {W S : Finset V} {x y : V} (i : G.State C)
    (hyW : y ∉ W.erase x) (hyS : y ∉ S)
    (hshort : 4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card) :
    (G.banned W x i S).card ≤ 2 * (G.banned W x i (insert y S)).card := by
  have h := G.next_half i hyW hyS (i.val x) hshort
  have split := card_filter_add_card_filter_not (s := G.banned W x i S)
    (fun s => s.val y = i.val x)
  rw [G.banned_insert]
  have hr : ((G.banned W x i S).card : ℝ) ≤ 2 * ((G.banned W x i S).filter
      fun s => ¬ s.val y = i.val x).card := by
    have := congrArg (Nat.cast (R := ℝ)) split
    push_cast at this
    linarith
  exact_mod_cast hr

/-- Banning along a set `F` of free sites loses at most a factor `2^|F|`. -/
lemma iterate {W : Finset V} {x : V} (i : G.State C) (F : Finset V)
    (hF : ∀ y ∈ F, y ∉ W.erase x)
    (hshort : ∀ S ⊆ F, ∀ y ∈ F, y ∉ S →
      4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card) :
    (G.banned W x i ∅).card ≤ 2 ^ F.card * (G.banned W x i F).card := by
  refine Finset.induction_on'
    (motive := fun T => (G.banned W x i ∅).card ≤ 2 ^ T.card * (G.banned W x i T).card)
    F (by simp) ?_
  intro a s ha hs has ih
  have step := G.halve i (hF a ha) has (hshort s hs a ha has)
  rw [card_insert_of_notMem has, pow_succ, mul_assoc]
  exact ih.trans (Nat.mul_le_mul_left _ step)

/-! ### Recolouring `x` -/

lemma legal_after {W : Finset V} {x : V} (i : G.State C) {s : G.State C}
    (hs : s ∈ G.banned W x i (G.nb x \ W)) : i.val x ∈ G.legal x s := by
  simp only [banned, mem_filter, mem_univ, true_and] at hs
  rw [G.allowed]
  intro z hz
  by_cases hzW : z ∈ W
  · have hzx : z ≠ x := by rintro rfl; exact G.loopless _ hz
    rw [hs.1 z (mem_erase.mpr ⟨hzx, hzW⟩)]
    exact i.property x z hz
  · exact (hs.2 z (mem_sdiff.mpr ⟨hz, hzW⟩)).symm

/-- After all bans, recolouring `x` to `i.val x` lands in the fibre of `W`
and is at most `q`-to-one. -/
lemma recolour (W : Finset V) (x : V) (i : G.State C) :
    (G.banned W x i (G.nb x \ W)).card ≤ Fintype.card C * (G.fixed W i).card := by
  have maps : Set.MapsTo (fun s => (G.paint x s (i.val x), s.val x))
      (G.banned W x i (G.nb x \ W) : Set (G.State C))
      (G.fixed W i ×ˢ (univ : Finset C) : Finset _) := by
    intro s hs
    have hl := G.legal_after i (mem_coe.mp hs)
    simp only [banned, mem_coe, mem_filter, mem_univ, true_and] at hs
    simp only [mem_coe, mem_product, fixed, mem_filter, mem_univ, true_and, and_true]
    intro y hy
    by_cases hyx : y = x
    · subst y; exact G.paint_at hl
    · rw [G.paint_off _ _ hyx]
      exact hs.1 y (mem_erase.mpr ⟨hyx, hy⟩)
  have inj : Set.InjOn (fun s => (G.paint x s (i.val x), s.val x))
      (G.banned W x i (G.nb x \ W) : Set (G.State C)) := by
    intro s _ t _ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    apply Subtype.ext
    funext z
    by_cases hz : z = x
    · subst z; exact e2
    · rw [← G.paint_off s (i.val x) hz, e1, G.paint_off t (i.val x) hz]
  calc _ ≤ (G.fixed W i ×ˢ (univ : Finset C)).card := card_le_card_of_injOn _ maps inj
    _ = _ := by rw [card_product, card_univ, mul_comm]

/-! ### The one-site floor -/

/-- The fibre of `W` has at least `(1/2)^d / q` of the mass of the fibre of
`W.erase x`, from the short-list hypothesis at the free neighbours of `x`. -/
theorem one_site_floor {b : ℝ} {d : ℕ} (deg : ∀ x, (G.nb x).card ≤ d)
    (hb : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (W : Finset V) (x : V) (i : G.State C)
    (short : ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S →
      4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card) :
    exp (-b) * fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) ≤
      fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i) := by
  rw [G.mass_erase, G.mass_fixed, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hF : ∀ y ∈ G.nb x \ W, y ∉ W.erase x := fun y hy hyW =>
    (mem_sdiff.mp hy).2 (mem_of_mem_erase hyW)
  have h1 := G.iterate i (G.nb x \ W) hF short
  have h2 := G.recolour W x i
  have hcard : (G.nb x \ W).card ≤ d := (card_le_card sdiff_subset).trans (deg x)
  have hnat : (G.banned W x i ∅).card ≤ 2 ^ d * (Fintype.card C * (G.fixed W i).card) :=
    h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hcard) h2)
  have hreal : ((G.banned W x i ∅).card : ℝ) ≤
      2 ^ d * ((Fintype.card C : ℝ) * (G.fixed W i).card) := by exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos (Fintype.card C) with hq | hq
  · rw [hq, Nat.cast_zero, div_zero] at hb
    exact absurd hb (not_le.mpr (exp_pos _))
  have hq' : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr hq
  have hc : (0:ℝ) ≤ (1/2)^d / Fintype.card C := by positivity
  calc exp (-b) * (G.banned W x i ∅).card
      ≤ (1/2)^d / Fintype.card C * (G.banned W x i ∅).card :=
        mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
    _ ≤ (1/2)^d / Fintype.card C * (2 ^ d * ((Fintype.card C : ℝ) * (G.fixed W i).card)) :=
        mul_le_mul_of_nonneg_left hreal hc
    _ = ((1/2:ℝ) * 2)^d * (G.fixed W i).card := by
        rw [mul_pow]
        field_simp
    _ = (G.fixed W i).card := by norm_num

/-- Exactly the `cond` hypothesis of `PaperB.Network.colouring`. -/
theorem cond_of_short {b : ℝ} {h m J d : ℕ} (deg : ∀ x, (G.nb x).card ≤ d)
    (hb : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (short : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S →
        4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card) :
    ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      exp (-b) * fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) ≤
        fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i) :=
  fun W hW hs x hx hE i => G.one_site_floor deg hb W x i (short W hW hs x hx hE i)

variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

/-- `colouring` with `cond` discharged by the short-list hypothesis. -/
theorem colouring_of_short {u b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (deg : ∀ x, (G.nb x).card ≤ d)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (short : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S →
        4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card)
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
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) :=
  G.colouring hq hJ hm hh hb hc hd deg hs hscale
    (G.cond_of_short (m := m) (J := J) deg hfloor short) conn tests

#print axioms fibre_avg
#print axioms next_half
#print axioms iterate
#print axioms recolour
#print axioms one_site_floor
#print axioms cond_of_short
#print axioms colouring_of_short
end PaperB.Network
