module
public import Main141

@[expose] public section

/-! The least palette from which every larger palette is feasible and
connected. The lower obstruction needs only the single palette a.
Connectivity at smaller palettes is left unrestricted. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

variable {d a b n : ℕ} {G : Network (Fin n)}

def terminal147 (d a b n : ℕ) (G : Network (Fin n)) :=
  ∃ c : ℕ, (c = a+1 ∨ c=b) ∧ located141 d c ∧
    IsLeast {j : ℕ | ∀ q ≥ j, feasible140 G q ∧ linked140 G q} c

theorem terminal_of147 (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (h : local140 d a b n G) : terminal147 d a b n G := by
  let S := {j : ℕ | ∀ q ≥ j, feasible140 G q ∧ linked140 G q}
  have hb : b ∈ S := fun q hq => ⟨(h.2.2 q hq).1,(h.2.2 q hq).2.1⟩
  have ha : ¬ linked140 G a := components_not_linked140 e.lower.1.1
    (h.2.1 a le_rfl ⟨e.lower.1.1,e.lower.1.2.1⟩)
  have hs : ∃ j, j ∈ S := ⟨b,hb⟩
  let c := Nat.find hs
  have hc : c ∈ S := Nat.find_spec hs
  have cl : a < c := lt_of_not_ge fun hca => ha (hc a hca).2
  have cu : c ≤ b := Nat.find_min' hs hb
  have gap := e.gap
  exact ⟨c,by omega,location141 hl e cl.le cu,hc,fun _ hj => Nat.find_min' hs hj⟩

theorem terminal_range147 :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      (¬exceptional140 d → a+1=b) ∧ likely137 d (terminal147 d a b) := by
  filter_upwards [endpoints141,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hd hl
  obtain ⟨a,b,e,he,_,h⟩ := hd
  exact ⟨a,b,e,he,h.mono (Eventually.of_forall fun _ _ hG => terminal_of147 hl e hG)⟩

/-- A single deterministic value of the terminal threshold holds with
high probability for this fixed degree. -/
def deterministic147 (d : ℕ) : Prop :=
  ∃ c : ℕ, located141 d c ∧ likely137 d (fun _ G =>
    IsLeast {j : ℕ | ∀ q ≥ j, feasible140 G q ∧ linked140 G q} c)

theorem deterministic_of147 :
    ∀ᶠ d : ℕ in atTop, ¬exceptional140 d → deterministic147 d := by
  filter_upwards [terminal_range147,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d hd hl
  obtain ⟨a,b,e,he,h⟩ := hd
  intro hx
  have heq := he hx
  refine ⟨b,location141 hl e (by omega) le_rfl,h.mono (Eventually.of_forall ?_)⟩
  rintro n G ⟨c,hc,_,hleast⟩
  exact (show c = b by omega) ▸ hleast

theorem terminal_density147 :
    Tendsto (fun D : ℕ =>
      (((range (D+1)).filter (fun d => ¬deterministic147 d)).card:ℝ)/D)
      atTop (nhds 0) := by
  obtain ⟨d₀,h₀⟩ := eventually_atTop.1 deterministic_of147
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (d₀:ℝ)).add negligible140
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun D => ?_)
  have hs : (range (D+1)).filter (fun d => ¬deterministic147 d) ⊆
      range d₀ ∪ (range (D+1)).filter exceptional140 := by
    intro d hd
    obtain ⟨hm,hbad⟩ := mem_filter.mp hd
    rcases lt_or_ge d d₀ with hd|hd
    · exact mem_union_left _ (mem_range.mpr hd)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,of_not_not (mt (h₀ d hd) hbad)⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hh
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.terminal_of147
#print axioms PaperB.Overlap107.terminal_range147
#print axioms PaperB.Overlap107.deterministic_of147
#print axioms PaperB.Overlap107.terminal_density147
