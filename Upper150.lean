module
public import Split150

@[expose] public section

/-! The upper portion of the residual range needs only existence of one completely frozen colouring. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def upperZone150 (d q : ℕ) : Prop :=
  smallPalette140 d q ∧ (d:ℝ)/q < log (d:ℝ)+10

def inputs150 (c : ℝ) (d : ℕ) : Prop :=
  (∀ q : ℕ, upperZone150 d q →
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f)) ∧
  (∀ q : ℕ, coreZone150 d q → saving150 c d q) ∧
  (∀ q : ℕ, coreZone150 d q → (d:ℝ) ≤ (2*(q:ℝ)-1)*log q-2 → plentiful150 d q)

theorem upper150 (h : likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f)) :
    likely137 d (fun _ G => feasible140 G q → components140 G q) := by
  apply h.mono
  filter_upwards [(eventually_ge_atTop 1).filter_mono (evenSizes115.le d)] with n hn
  rintro G ⟨_,hf⟩ _
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨S,hs,hf⟩ := hf.components
  exact ⟨S,hs,fun s h t _ ht => (hf s h).2 t ht⟩

theorem by_palette150 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, inputs150 c d → ∀ q, smallPalette140 d q →
      likely137 d (fun _ G => feasible140 G q → components140 G q) := by
  filter_upwards [core_zone150 hc,eventually_gt_atTop 0] with d hd hp
  intro hi q hq
  rcases lt_or_ge ((d:ℝ)/q) (log (d:ℝ)+10) with hr|hr
  · exact upper150 (hi.1 q ⟨hq,hr⟩)
  rcases le_total ((d:ℝ)/q) (2*log (q:ℝ)) with ht|ht
  · have hb : coreZone150 d q := ⟨hq.1,hr,ht⟩
    exact hd q hb (hi.2.1 q hb) (hi.2.2 q hb)
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.1
  have hh := (le_div_iff₀ (by linarith : 0 < (q:ℝ))).mp ht
  have hn := no148 hp hq.1 (impossible148 hq.1 (by linarith only [hh]))
  exact hn.mono (Eventually.of_forall fun _ _ hg hf => (hg hf).elim)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.upper150
#print axioms PaperB.Overlap107.by_palette150
