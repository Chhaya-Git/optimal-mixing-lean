module
public import Integrated37
public import Accuracy37
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! A proper colouring is a function satisfying the edge inequalities.
The exterior of a site forgets exactly that site's value. This file
identifies its conditional update with uniform choice from the legal
colours and proves commutation for distinct non-neighbouring sites. -/
noncomputable section
open scoped Classical
open Finset Real Flags.Secant

namespace PaperB

structure Network (V : Type*) where
  nb : V → Finset V
  loopless : ∀ x, x ∉ nb x
  sym : ∀ x y, y ∈ nb x ↔ x ∈ nb y

namespace Network

variable {V C : Type*} (G : Network V)

def proper (s : V → C) : Prop := ∀ x, ∀ y ∈ G.nb x, s x ≠ s y

abbrev State (C : Type*) := {s : V → C // G.proper s}

def pin (U : Finset V) (s : G.State C) : V → Option C :=
  fun x => if x ∈ U then none else some (s.val x)

lemma pin_eq {U : Finset V} {s t : G.State C} :
    G.pin U s = G.pin U t ↔ ∀ y ∉ U, s.val y = t.val y := by
  constructor
  · intro h y hy
    simpa [pin, hy] using congrFun h y
  · intro h
    funext y
    by_cases hy : y ∈ U
    · simp [pin, hy]
    · simp [pin, hy, h y hy]

lemma agree {s t : G.State C} {x y : V} (h : G.pin {x} s = G.pin {x} t) (hn : y ≠ x) :
    s.val y = t.val y :=
  G.pin_eq.mp h y (by simpa using hn)

variable [Fintype C]

def legal (x : V) (s : G.State C) : Finset C :=
  univ.filter fun a => ∀ y ∈ G.nb x, a ≠ s.val y

lemma allowed (x : V) (s : G.State C) (a : C) :
    a ∈ G.legal x s ↔ ∀ y ∈ G.nb x, a ≠ s.val y := by simp [legal]

lemma current (x : V) (s : G.State C) : s.val x ∈ G.legal x s :=
  (G.allowed _ _ _).mpr (s.property x)

lemma size_pos (x : V) (s : G.State C) : 0 < ((G.legal x s).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_, G.current x s⟩)

lemma legal_eq {x : V} {s t : G.State C} (h : ∀ z ∈ G.nb x, s.val z = t.val z) :
    G.legal x s = G.legal x t := by
  ext a
  rw [G.allowed, G.allowed]
  exact forall_congr' fun z => forall_congr' fun hz => by rw [h z hz]

lemma outside_list {x : V} {s t : G.State C} (h : G.pin {x} s = G.pin {x} t) :
    G.legal x s = G.legal x t := by
  apply G.legal_eq
  intro z hz
  apply G.agree h
  rintro rfl
  exact G.loopless _ hz

lemma proper_update {x : V} {s : G.State C} {a : C} (ha : a ∈ G.legal x s) :
    G.proper (Function.update s.val x a) := by
  intro y z hyz
  have hne : y ≠ z := by rintro rfl; exact G.loopless _ hyz
  by_cases hy : y = x
  · subst y
    simpa [Function.update_of_ne hne.symm] using (G.allowed _ _ _).mp ha z hyz
  by_cases hz : z = x
  · subst z
    simpa [Function.update_of_ne hy] using ((G.allowed _ _ _).mp ha y ((G.sym _ _).mp hyz)).symm
  simpa [Function.update_of_ne hy, Function.update_of_ne hz] using s.property y z hyz

/-- An illegal proposal does nothing. We average only over legal proposals. -/
def paint (x : V) (s : G.State C) (a : C) : G.State C :=
  if h : a ∈ G.legal x s then ⟨Function.update s.val x a, G.proper_update h⟩ else s

lemma paint_at {x : V} {s : G.State C} {a : C} (ha : a ∈ G.legal x s) :
    (G.paint x s a).val x = a := by simp [paint, ha]

lemma paint_off {x z : V} (s : G.State C) (a : C) (hz : z ≠ x) :
    (G.paint x s a).val z = s.val z := by
  unfold paint
  split <;> simp [Function.update_of_ne hz]

lemma paint_pin (x : V) (s : G.State C) (a : C) :
    G.pin {x} s = G.pin {x} (G.paint x s a) := by
  apply G.pin_eq.mpr
  exact fun y hy => (G.paint_off s a (by simpa using hy : y ≠ x)).symm

lemma other_list {x y : V} (s : G.State C) (b : C) (h : y ∉ G.nb x) :
    G.legal x (G.paint y s b) = G.legal x s := by
  apply G.legal_eq
  intro z hz
  apply G.paint_off
  rintro rfl
  exact h hz

lemma paint_comm {x y : V} {s : G.State C} {a b : C} (hxy : y ≠ x) (h : y ∉ G.nb x)
    (ha : a ∈ G.legal x s) (hb : b ∈ G.legal y s) :
    G.paint x (G.paint y s b) a = G.paint y (G.paint x s a) b := by
  apply Subtype.ext
  funext z
  by_cases hx : z = x
  · subst z
    rw [G.paint_at (by rw [G.other_list s b h]; exact ha),
      G.paint_off _ _ hxy.symm, G.paint_at ha]
  by_cases hy : z = y
  · subst z
    rw [G.paint_off _ _ hxy, G.paint_at hb,
      G.paint_at (by rw [G.other_list s a (mt (G.sym x y).mpr h)]; exact hb)]
  rw [G.paint_off _ _ hx, G.paint_off _ _ hy, G.paint_off _ _ hy, G.paint_off _ _ hx]

/-- The cap parameter u is κ log d in the application. -/
def rate (u : ℝ) (x : V) (s : G.State C) : ℝ :=
  (G.legal x s).card / max u ((G.legal x s).card : ℝ)

lemma rate_pos (u : ℝ) (x : V) (s : G.State C) : 0 < G.rate u x s :=
  div_pos (G.size_pos x s) ((G.size_pos x s).trans_le (le_max_right _ _))

def siteLaw (C : Type*) [Fintype C] (u : ℝ) (x : V) :
    Update (G.State C) (V → Option C) where
  label := G.pin {x}
  amp s := √(G.rate u x s)
  outside := by
    intro i j h
    change G.pin {x} i = G.pin {x} j at h
    simp only [rate, G.outside_list h]

lemma amp_sq (u : ℝ) (x : V) (s : G.State C) :
    (G.siteLaw C u x).amp s ^ 2 = G.rate u x s :=
  Real.sq_sqrt (G.rate_pos u x s).le

lemma amp_bound (u : ℝ) (x : V) (s : G.State C) :
    (G.siteLaw C u x).amp s ^ 2 ≤ 1 := by
  rw [G.amp_sq, rate]
  exact div_le_one_of_le₀ (le_max_right _ _) ((G.size_pos x s).le.trans (le_max_right _ _))

variable [Fintype V]

def uniform (_s : G.State C) : ℝ := (Fintype.card (G.State C) : ℝ)⁻¹

lemma uniform_pos (s : G.State C) : 0 < G.uniform s := by
  let : Nonempty (G.State C) := ⟨s⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma uniform_sum [Nonempty (G.State C)] : (∑ s : G.State C, G.uniform s) = 1 := by
  simp [uniform]

lemma fibre_sum (x : V) (s : G.State C) (f : G.State C → ℝ) :
    (∑ t, if G.pin {x} s = G.pin {x} t then f t else 0) =
      ∑ a ∈ G.legal x s, f (G.paint x s a) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => G.paint x s a)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _, G.paint_pin x s a⟩
  · intro a ha b hb hab
    exact (G.paint_at ha).symm.trans
      ((congrArg (fun t : G.State C => t.val x) hab).trans (G.paint_at hb))
  · intro t ht
    have eq := (mem_filter.mp ht).2
    have ha : t.val x ∈ G.legal x s := by rw [G.outside_list eq]; exact G.current x t
    refine ⟨_, ha, Subtype.ext ?_⟩
    funext z
    by_cases hz : z = x
    · subst z; exact G.paint_at ha
    · exact (G.paint_off s _ hz).trans (G.agree eq hz)
  · intros; rfl

lemma row_mass (u : ℝ) (x : V) (s : G.State C) :
    (G.siteLaw C u x).denom G.uniform s = (G.legal x s).card * G.uniform s := by
  simp only [Update.denom, siteLaw]
  convert (G.fibre_sum x s G.uniform).trans _ using 1
  · apply sum_congr rfl
    intro t _
    by_cases h : G.pin {x} s = G.pin {x} t <;> simp [h]
  simp [uniform]

/-- The legal list includes the current colour. -/
def draw (x : V) (f : G.State C → ℝ) (s : G.State C) : ℝ :=
  (∑ a ∈ G.legal x s, f (G.paint x s a)) / (G.legal x s).card

lemma avg_draw (u : ℝ) (x : V) (f : G.State C → ℝ) (s : G.State C) :
    (G.siteLaw C u x).avg G.uniform f s = G.draw x f s := by
  unfold Update.avg Update.w
  rw [G.row_mass]
  calc
    _ = (∑ t, if G.pin {x} s = G.pin {x} t then f t else 0) / (G.legal x s).card := by
      rw [div_eq_mul_inv _ ((G.legal x s).card : ℝ), Finset.sum_mul]
      refine sum_congr rfl fun t _ => ?_
      simp only [siteLaw]
      by_cases eq : G.pin {x} s = G.pin {x} t <;> simp only [eq, ↓reduceIte]
      · have h₁ := (G.size_pos x s).ne'
        have h₂ := (G.uniform_pos s).ne'
        rw [show G.uniform t = G.uniform s by rfl]
        field_simp
      · simp
    _ = _ := by rw [G.fibre_sum]; rfl

def heat (f : G.State C → ℝ) (s : G.State C) : ℝ :=
  (∑ x, G.draw x f s) / Fintype.card V

lemma step_eq (u : ℝ) :
    Walk.step (G.uniform (C := C)) (G.siteLaw C u) = G.heat := by
  funext f s
  simp only [Walk.step, heat, G.avg_draw]

omit [Fintype V] in
lemma paint_amp {x y : V} (s : G.State C) (b : C) (h : y ∉ G.nb x) (u : ℝ) :
    (G.siteLaw C u x).amp (G.paint y s b) = (G.siteLaw C u x).amp s := by
  simp only [siteLaw, rate, G.other_list s b h]

omit [Fintype V] in
lemma draw_comm {x y : V} (h : y ∉ insert x (G.nb x)) (f : G.State C → ℝ) (s : G.State C) :
    G.draw y (G.draw x f) s = G.draw x (G.draw y f) s := by
  obtain ⟨hne, hn⟩ := not_or.mp (mt mem_insert.mpr h)
  have hn' := mt (G.sym x y).mpr hn
  simp only [draw, G.other_list s _ hn, G.other_list s _ hn', div_eq_mul_inv,
    ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]
  congr 2
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => congrArg f (G.paint_comm hne hn ha hb)

omit [Fintype V] in
lemma draw_diff {x y : V} (hn : y ∉ G.nb x) (u : ℝ) (f g : G.State C → ℝ) (s : G.State C) :
    G.draw y (fun t => (G.siteLaw C u x).amp t * (f t - g t)) s =
      (G.siteLaw C u x).amp s * (G.draw y f s - G.draw y g s) := by
  simp only [draw, G.paint_amp s _ hn u, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

lemma explicitQ (u : ℝ) (x : V) (f : G.State C → ℝ) :
    (G.siteLaw C u x).Q G.uniform f =
      fun s => (G.siteLaw C u x).amp s * (f s - G.draw x f s) := by
  funext s
  rw [Update.Q_apply, G.avg_draw]

lemma q_comm {x y : V} (h : y ∉ insert x (G.nb x)) (u : ℝ) (f : G.State C → ℝ) :
    (G.siteLaw C u y).Q G.uniform ((G.siteLaw C u x).Q G.uniform f) =
    (G.siteLaw C u x).Q G.uniform ((G.siteLaw C u y).Q G.uniform f) := by
  have hn := (not_or.mp (mt mem_insert.mpr h)).2
  funext s
  simp only [G.explicitQ, G.draw_diff hn, G.draw_diff (mt (G.sym x y).mpr hn), G.draw_comm h]
  ring

def near (x : V) := insert x (G.nb x)

lemma commute (u : ℝ) :
    Chain.localComm (G.uniform (C := C)) (G.siteLaw C u) G.near := by
  intro x y h f
  simp only [Update.site, LinearMap.comp_apply, G.q_comm h]

omit [Fintype V] in
lemma compatible (u : ℝ) (U : Finset V) :
    Adaptive.Fibre.compatible (G.siteLaw C u) U (G.pin U) := by
  intro x hx i j h
  apply G.pin_eq.mpr
  intro y hy
  exact G.agree h (by rintro rfl; exact hy hx)

def move (U : Finset V) (s t : G.State C) : Prop :=
  ∃ x ∈ U, ∃ a ∈ G.legal x s, G.paint x s a = t

omit [Fintype V] in
lemma edge_eq (u : ℝ) (U : Finset V) :
    Chain.edge (G.siteLaw C u) U = G.move U := by
  funext s t
  apply propext
  constructor
  · rintro ⟨x,hx,he,_⟩
    have ha : t.val x ∈ G.legal x s := by rw [G.outside_list he]; exact G.current x t
    refine ⟨x,hx,_,ha,Subtype.ext ?_⟩
    funext z
    by_cases hz : z = x
    · subst z; exact G.paint_at ha
    · exact (G.paint_off s _ hz).trans (G.agree he hz)
  · rintro ⟨x,hx,a,_,rfl⟩
    exact ⟨x,hx,G.paint_pin x s a,(Real.sqrt_pos.mpr (G.rate_pos u x s)).ne'⟩

#print axioms step_eq
#print axioms commute
#print axioms edge_eq
end Network
end PaperB
