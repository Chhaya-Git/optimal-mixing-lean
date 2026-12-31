module
public import Rec45
public import Terminal45

@[expose] public section

/-! From the graph redraws to a one-site estimate under a normalised row comparison. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Frame45 Rec45 Boundary44 Geometry45 Shape45
namespace Centre45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)

lemma coverage (z : V) :
    ((((setup H x).N z).filter ((setup H x).missed (z,z))).card : ℝ) ≤
      (setup H x).D0 / 4 := by
  have hsub : ((setup H x).N z).filter ((setup H x).missed (z,z)) ⊆ G.nb z \ I G z z x := by
    intro v hv
    obtain ⟨hn, hm⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hn, fun hi => hm (v,z) (mem_image.mpr ⟨v,hi,rfl⟩) rfl⟩
  have hn := (card_le_card hsub).trans (cost_unicyclic G z z x (H.ball z)).1
  have hh : ((((setup H x).N z).filter ((setup H x).missed (z,z))).card : ℝ) ≤ 4 := by
    exact_mod_cast hn
  have hd : (16:ℝ) ≤ (setup H x).D0 := by
    change (16:ℝ) ≤ Size45.D ℓ
    exact_mod_cast Size45.lower H.min
  linarith

def price (ℓ A : ℝ) : ℝ := 2*A*exp (-(exp ℓ / ℓ^10)) *
  (1 + 2 * exp ℓ / Size45.D ℓ * ∑ k ∈ range 4, (exp ℓ / (2 * (Size45.D ℓ:ℝ))) ^ k)

def region (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V)
    (s : LState G L) : Prop := inT G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4 x

/-- The outstanding inputs. No bound on the probability of a local redraw
failure occurs in these hypotheses. All weights are for the same site x. -/
structure Rows (H : Frame G L ℓ K) (x : V) where
  Emp : LState G L → Prop
  e : ℝ
  he : Rare44.mass Emp ≤ e * Fintype.card (LState G L)
  β : ℝ
  hβ : 0 ≤ β
  hβ1 : β ≤ 1
  hβd : 64 * β * exp ℓ ≤ 3 * (setup H x).D0
  R : LState G L → V → V → ℝ
  hR : ∀ s, ¬ Emp s ∧ region G L ℓ x s → ∀ u v, 0 ≤ R s u v
  hRL : ∀ s, ¬ Emp s ∧ region G L ℓ x s → ∀ u v, R s u v =
    (if u = v then 1 else 0) + ∑ w, R s u w * (setup H x).Lk 4 β s w v
  wt : V → LState G L → ℝ
  nn : ∀ z s, 0 ≤ wt z s
  row : ∀ s, ∑ z, wt z s ≤ 1
  norm : ∀ s, ¬ Emp s ∧ region G L ℓ x s → ∀ z, wt z s = R s x z / ∑ y, R s x y
  A : ℝ
  hA : 0 ≤ A
  compare : ∀ z a s t, 0 < (centreDraw G L ℓ x z a).P s t →
    ¬ Emp t ∧ region G L ℓ x t → wt z t ≤ A * wt z s
  budget : e + Terminal45.price ℓ + price ℓ A ≤ 1/4

theorem interior (M : Rows H x) :
    Rare44.mass (fun s => ¬ M.Emp s ∧ region G L ℓ x s) ≤
      price ℓ M.A * Fintype.card (LState G L) :=
  (setup H x).centre_green_rare 4 M.β (exp ℓ) M.hβ M.hβ1 M.hβd (exp_pos _).le H.deg
    (fun z => (z,z)) (fun _ => rfl) (coverage H x) _ x (fun _ hs => hs.2)
    M.R M.hR M.hRL M.wt M.nn M.row M.norm (centreDraw G L ℓ x) _
    (exp_pos _).le (Rec45.centre_hit H x) M.A M.hA M.compare

theorem quarter (M : Rows H x) :
    4 * Rare44.mass (fun s : LState G L => Frame45.short L ℓ s x) ≤
      Fintype.card (LState G L) := by
  refine Rare44.quarter_of_cover _ M.Emp _ _ ?_ _ _ _ M.he (Terminal45.bound H x)
    (interior H x M) M.budget
  intro s hs
  by_cases h : M.Emp s
  · exact Or.inl h
  by_cases r : region G L ℓ x s
  · exact Or.inr (Or.inr ⟨h, r⟩)
  exact Or.inr (Or.inl ⟨hs,r⟩)

end Centre45
#print axioms Centre45.interior
#print axioms Centre45.quarter
