module
public import Frame105

@[expose] public section

/-! Resolvent rows for the direct short-list test. The kernel is contractive
on every state, so the normalisation can be made without an exceptional set. -/
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Cutoff45 Shape45 Boundary44
set_option maxHeartbeats 1800000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ b : ℝ}

def kernel (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (s : LState G L) : V → V → ℝ :=
  Lw G.nb (fun y => region G L ℓ b y s) (Size45.D ℓ) ((exp ℓ ^ 3)⁻¹)

def Test (G : Network V) (L : V → Finset C) (ℓ b : ℝ) (s : LState G L) : Prop :=
  ∀ f : V → ℝ, 4 * ∑ u, (∑ v, kernel G L ℓ b s u v * f v)^2 ≤ ∑ u, (f u)^2

/-- A redraw at distance two affects the short-list predicate up to distance
three. The sole subsequent level adds one further edge to the radius. -/
theorem local_edit (x z : V) (a : Option (Fin 0 × V × V)) (s t : LState G L)
    (hp : 0 < (centreDraw G L b x z a).P s t) :
    ∀ y, ¬ Locality45.reach G 4 z y → (region G L ℓ b y s ↔ region G L ℓ b y t) := by
  have hoff := (Root44.support L (lim b) (U_indep G z z x) hp).1
  have he : ∀ y, ¬ Locality45.reach G 2 z y → s.1.val y = t.1.val y :=
    fun y hy => (hoff y fun hh => hy (Locality45.sites hh)).symm
  exact Locality45.inT_eq (Locality45.short_eq (ℓ:=b) he) (Size45.D ℓ) 0

theorem solve (H : Frame G L ℓ b) (s : LState G L) (hs : Test G L ℓ b s) :
    ∃ Z : V → V → ℝ, WideResolve99.Resolvent (kernel G L ℓ b s) Z := by
  have hnn : ∀ u v, 0 ≤ kernel G L ℓ b s u v :=
    Lw_nonneg G.nb _ (WideResolve99.constants H.min).2.1.le (by positivity)
  have hsym : ∀ u v, kernel G L ℓ b s u v = kernel G L ℓ b s v u := by
    intro u v
    unfold kernel Lw
    simp only [G.sym u v, mul_comm (tw _ _ u) (tw _ _ v)]
  obtain ⟨Z,h₁,h₂,h₃,h₄,h₅⟩ := Inverse45.exists_green _ hnn hsym hs
  exact ⟨Z,h₁,h₂,h₃,h₄,h₅⟩

theorem rows (H : Frame G L ℓ b) (x : V) (safe : ∀ s, Test G L ℓ b s) :
    ∃ (R : LState G L → V → V → ℝ) (w : V → LState G L → ℝ),
      (∀ s, WideResolve99.Resolvent (kernel G L ℓ b s) (R s)) ∧
      (∀ z s, 0 ≤ w z s) ∧ (∀ s, ∑ z, w z s ≤ 1) ∧
      (∀ s z, w z s = R s x z / ∑ y, R s x y) ∧
      (∀ z a s t, 0 < (centreDraw G L b x z a).P s t → w z t ≤ exp ℓ ^ 350 * w z s) := by
  obtain ⟨hd,hD,hDd,_⟩ := WideResolve99.constants H.min
  choose R res using fun s => solve H s (safe s)
  let w : V → LState G L → ℝ := fun z s => R s x z / ∑ y, R s x y
  refine ⟨R,w,res,?_,?_,fun _ _ => rfl,?_⟩
  · exact fun z s => div_nonneg ((res s).nn x z) (sum_nonneg (fun y _ => (res s).nn x y))
  · intro s
    unfold w
    rw [← sum_div]
    by_cases h : (∑ z, R s x z) = 0
    · rw [h]; norm_num
    · rw [div_self h]
  intro z a s t hp
  have hu : ∀ y, ¬ Locality45.reach G 8 z y → (region G L ℓ b y s ↔ region G L ℓ b y t) :=
    fun y hy => local_edit x z a s t hp y (fun he => hy (Locality45.mono (by decide : 4 ≤ 8) he))
  have rs := res s
  have rt := res t
  exact Compare45.compare G.nb (fun y => region G L ℓ b y s) (fun y => region G L ℓ b y t)
    (Locality45.reach G 8 z) (exp ℓ) (Size45.D ℓ) hd hD hu (R s) (R t)
    rs.nn rt.nn rs.upper rt.upper
    (Path45.lower G _ _ _ hd hD hDd _ rs.nn rs.left rs.right z)
    (Path45.lower G _ _ _ hd hD hDd _ rt.nn rt.left rt.right z)
    rs.left rs.right rt.left rt.right rs.sym rt.sym x z

end High105
#print axioms High105.local_edit
#print axioms High105.solve
#print axioms High105.rows
