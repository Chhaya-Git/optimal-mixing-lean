module
public import Redraw38

@[expose] public section

/-! The conditional law of a redraw on an independent set.
The set of selected vertices may itself depend on the observed exterior.
The projection keeps the exterior and the skipped values. -/

noncomputable section
open scoped Classical
open Finset
namespace Flags.Secant.Update
variable {Ω T S : Type*} [Fintype Ω] {p : Ω → ℝ}

lemma event_sum (P : Update Ω T) (p f : Ω → ℝ) (s : Ω) :
    P.avg p f s = pair p (fun i => if P.label s = P.label i then 1 else 0) f /
      P.denom p s := by
  unfold avg w pair
  rw [div_eq_mul_inv _ (P.denom p s), Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases ht : P.label s = P.label i <;> simp [ht,div_eq_mul_inv]
  ring

lemma compare_row (P : Update Ω T) (Q : Update Ω S) (s : Ω)
    (h : ∀ i, P.label s = P.label i ↔ Q.label s = Q.label i) (p f : Ω → ℝ) :
    P.avg p f s = Q.avg p f s := by
  simp only [avg, w, denom, h]

lemma absorb (P : Update Ω T) (Q : Update Ω S) (hp : ∀ i, 0 < p i)
    (h : ∀ i j, Q.label i = Q.label j → P.label i = P.label j) (f : Ω → ℝ) :
    P.avg p (Q.avg p f) = P.avg p f := by
  funext i
  let k := fun j => if P.label i = P.label j then (1:ℝ) else 0
  have he : Q.avg p k = k := by
    refine funext (Q.fixed p hp k ?_)
    intro j t ht
    unfold k
    rw [h j t ht]
  rw [event_sum, event_sum P p f]
  change pair p k _ / _ = pair p k f / _
  rw [← Q.avg_symm, he]

/-- Refining the observation can only reduce the squared prediction error. -/
lemma refine_cost (P : Update Ω T) (Q : Update Ω S) (hp : ∀ i, 0 < p i)
    (h : ∀ i j, Q.label i = Q.label j → P.label i = P.label j) (f : Ω → ℝ) :
    mass p (f - Q.avg p f) ≤ mass p (f - P.avg p f) := by
  have h₁ := Walk.projection hp P (Q.avg p f)
  rw [P.absorb Q hp h f] at h₁
  have hn := le_trans (le_add_of_nonneg_right (sum_nonneg (fun i _ =>
    mul_nonneg (hp i).le (sq_nonneg _)))) h₁.le
  have he (R : Update Ω S) := Walk.projection hp R f
  change (∑ i, p i * (f i - Q.avg p f i)^2) ≤ ∑ i, p i * (f i - P.avg p f i)^2
  linarith only [he Q, Walk.projection hp P f, hn]

end Flags.Secant.Update

open Flags.Secant
namespace PaperB.Network

variable {V C : Type*} (G : Network V)
def independent (U : Finset V) := ∀ x ∈ U, ∀ y ∈ G.nb x, y ∉ U

lemma independent.subset {G : Network V} {U W : Finset V} (h : G.independent U)
    (hs : W ⊆ U) : G.independent W :=
  fun x hx y hy h' => h x (hs hx) y hy (hs h')

def block (C : Type*) (U : Finset V) : Update (G.State C) (V → Option C) where
  label := G.pin U
  amp := fun _ => 1
  outside := by intros; rfl

variable [Fintype C]

lemma list_on_exterior {U : Finset V} (h : G.independent U) {x : V} (hx : x ∈ U)
    {s t : G.State C} (hp : G.pin U s = G.pin U t) :
    G.legal x s = G.legal x t :=
  G.legal_eq fun y hy => G.pin_eq.mp hp y (h x hx y hy)

variable [Fintype V]

lemma scan_const (u : ℝ) (f : G.State C → ℝ) (l : List V)
    (hi : G.independent l.toFinset) {s t : G.State C}
    (hp : G.pin l.toFinset s = G.pin l.toFinset t) :
    Redraw.scan G.uniform (G.siteLaw C u) f l s =
    Redraw.scan G.uniform (G.siteLaw C u) f l t := by
  induction l generalizing s t with
  | nil =>
    have eq : s = t := Subtype.ext (funext fun y => G.pin_eq.mp hp y (by simp))
    rw [eq]
  | cons x xs ih =>
    have hl := G.list_on_exterior hi (show x ∈ (x::xs).toFinset by simp) hp
    have hsub : xs.toFinset ⊆ (x::xs).toFinset := by simp
    rw [Redraw.scan, G.avg_draw, G.avg_draw, draw, draw, ← hl]
    congr 1
    refine sum_congr rfl fun a ha => ih (hi.subset hsub) (G.pin_eq.mpr ?_)
    intro z hz
    by_cases hzx : z = x
    · subst z
      rw [G.paint_at ha, G.paint_at (hl ▸ ha : a ∈ G.legal x t)]
    rw [G.paint_off _ _ hzx, G.paint_off _ _ hzx]
    exact G.pin_eq.mp hp z (by simpa [hzx] using hz)

lemma scan_averaged (u : ℝ) (f : G.State C → ℝ) (U : Finset V) (l : List V)
    (h : ∀ x ∈ l, x ∈ U) :
    (G.block C U).avg G.uniform (Redraw.scan G.uniform (G.siteLaw C u) f l) =
      (G.block C U).avg G.uniform f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [Redraw.scan, Update.absorb _ _ G.uniform_pos _]
    · exact ih (fun y hy => h y (by simp [hy]))
    · exact G.compatible u U x (h x (by simp))

theorem block_eq (u : ℝ) (f : G.State C → ℝ) (l : List V)
    (hi : G.independent l.toFinset) :
    (G.block C l.toFinset).avg G.uniform f =
      Redraw.scan G.uniform (G.siteLaw C u) f l := by
  rw [← G.scan_averaged u f _ l (by simp)]
  exact funext ((G.block C l.toFinset).fixed _ G.uniform_pos _
    (fun _ _ hp => G.scan_const u f l hi hp))

/-- An exterior-dependent subset of an independent candidate set. -/
structure Plan (C : Type*) (U : Finset V) where
  chosen : G.State C → Finset V
  sub : ∀ s, chosen s ⊆ U
  outside : ∀ s t, G.pin U s = G.pin U t → chosen s = chosen t

def selected {U : Finset V} (m : G.Plan C U) :
    Update (G.State C) ((V → Option C) × (V → Option C)) where
  label s := (G.pin U s, G.pin (m.chosen s) s)
  amp _ := 1
  outside := by intros; rfl

omit [Fintype V] [Fintype C] in
lemma selected_eq {U : Finset V} (m : G.Plan C U) (s t : G.State C) :
    (G.selected m).label s = (G.selected m).label t ↔
      G.pin (m.chosen s) s = G.pin (m.chosen s) t := by
  change (G.pin U s, G.pin (m.chosen s) s) = (G.pin U t, G.pin (m.chosen t) t) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h,h'⟩
    rwa [← m.outside s t h] at h'
  · intro h
    have hu : G.pin U s = G.pin U t := G.pin_eq.mpr
      (fun y hy => G.pin_eq.mp h y (fun he => hy (m.sub s he)))
    exact ⟨hu,by rwa [← m.outside s t hu]⟩

/-- The retained list is chosen once at the start of the experiment. -/
theorem selected_scan (u : ℝ) {U : Finset V} (hi : G.independent U) (m : G.Plan C U)
    (f : G.State C → ℝ) (s : G.State C) :
    (G.selected m).avg G.uniform f s =
      Redraw.scan G.uniform (G.siteLaw C u) f (m.chosen s).toList s := by
  have he := (G.selected m).compare_row (G.block C (m.chosen s)) s
    (G.selected_eq m s) G.uniform f
  have hh := G.block_eq u f (m.chosen s).toList (by simpa using hi.subset (m.sub s))
  rw [toList_toFinset] at hh
  exact he.trans (congrFun hh s)

omit [Fintype V] in
def byLength {U : Finset V} (hi : G.independent U) (ok : V → ℕ → Prop) :
    G.Plan C U where
  chosen s := U.filter fun x => ok x (G.legal x s).card
  sub _ := filter_subset _ _
  outside := by
    intro s t h
    exact filter_congr fun x hx => by rw [G.list_on_exterior hi hx h]

theorem selected_cost {I : Type*} [Fintype I] (u : ℝ) (hu : 1 ≤ u)
    (U : I → Finset V) (hi : ∀ j, G.independent (U j))
    (m : ∀ j, G.Plan C (U j)) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) {b : ℝ}
    (hb : ∀ x, (∑ j, if x ∈ U j then w j else 0) ≤ b) (f : G.State C → ℝ) :
    (∑ j, w j * mass G.uniform (f - (G.selected (m j)).avg G.uniform f)) ≤
      b * ((u+1) * pair G.uniform f (Chain.gen G.uniform (G.siteLaw C u) univ f)) := by
  have hr (x : V) (s : G.State C) : 1 ≤ (u+1) * (G.siteLaw C u x).amp s ^ 2 := by
    rw [G.amp_sq, rate]
    refine Redraw.one_ban hu ?_ (by linarith)
    exact_mod_cast (card_pos.mpr ⟨_, G.current x s⟩ : 0 < (G.legal x s).card)
  refine le_trans ?_ (Redraw.incidence G.uniform_pos (G.siteLaw C u) f
    (fun j => (U j).toList) w (by linarith : 0 ≤ u+1) hr hw
    (fun j => nodup_toList _) (by simpa using hb))
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have he := G.block_eq u f (U j).toList (by simpa using hi j)
  rw [toList_toFinset] at he
  rw [← he]
  apply Update.refine_cost _ _ G.uniform_pos
  intro s t h
  exact congrArg Prod.fst h

#print axioms selected_scan
#print axioms selected_cost
end PaperB.Network
