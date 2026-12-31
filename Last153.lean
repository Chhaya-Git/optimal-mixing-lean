module
public import Factor153
public import Formula153
public import Asymptotic153
public import Rates153

@[expose] public section

/-! For adjacent tests the last palette with an isolated colouring can be computed from d alone. This conclusion is independent of the below-band components theorem. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}
variable {A δ γ : ℝ}

open scoped PaperB.ComparedNumerals in
def wins153 (d q : ℕ) : Prop :=
  2 ≤ q ∧ (q:ℝ) ≤ d/(log d - 2*log (log d) + log 2) ∧ 1 < factor153 d q

theorem last153 {G : Network (Fin n)} (hn : 0 < n) (e : endpoints140 d a b)
    (ha : a+1=b) (h : paper147 A δ γ d a b n G) :
    IsGreatest {q : ℕ | Y115 q G ≠ 0} a := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨(h.2.1 a e.lower.1).1,?_⟩
  intro q hq
  by_contra! hu
  have hlink := (h.2.2.1.2.2 q (by omega)).2.1
  apply hq
  apply zero152
  rintro ⟨c,hc⟩
  exact hc.disconnected (e.lower.1.1.trans hu.le) hlink

def terminalTest153 (d a n : ℕ) (G : Network (Fin n)) : Prop :=
  IsGreatest {q : ℕ | Y115 q G ≠ 0} a ∧
  IsLeast {j : ℕ | ∀ q ≥ j, feasible140 G q ∧ linked140 G q} (a+1) ∧
  ∀ q ≥ a+1, optimum151 G d q

theorem typical153 : ∀ᶠ d : ℕ in atTop, ¬exceptional140 d →
    ∃ a : ℕ, IsGreatest {q | wins153 d q} a ∧
      likely137 d (terminalTest153 d a) := by
  filter_upwards [intersection152 (A:=0) (δ:=1) le_rfl zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d hh hl
  intro hx
  obtain ⟨a,b,e,h⟩ := hh
  have ha := e.gap.resolve_right (fun he => hx ⟨a,b,e,he⟩)
  refine ⟨a,exact153 hl e ha,(h 1 zero_lt_one).regular ?_⟩
  intro n hn G _ hG
  obtain ⟨c,hc,_,hs⟩ := hG.1.2.2.2
  have hca : c = a+1 := by omega
  exact ⟨last153 hn e ha hG.1,hca ▸ hs,fun q hq => hG.2.2.2.1 q (by omega)⟩

theorem first153 (hjs : ∀ᶠ d : ℕ in atTop, likely137 d (reduced148 d)) :
    ∀ᶠ d : ℕ in atTop, ¬exceptional140 d →
    ∃ a : ℕ, IsGreatest {q | wins153 d q} a ∧ likely137 d (fun n G =>
      terminalTest153 d a n G ∧
      IsLeast {q | feasible140 G q ∧ linked140 G q} (a+1) ∧
      ∀ q, feasible140 G q → (linked140 G q ↔ a+1 ≤ q)) := by
  filter_upwards [typical153,extension152 (A:=0) (δ:=1) le_rfl zero_lt_one hjs,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d ht he hl
  intro hx
  obtain ⟨a,b,e,h⟩ := he
  obtain ⟨p,hp,hu⟩ := ht hx
  have ha := e.gap.resolve_right (fun hh => hx ⟨a,b,e,hh⟩)
  have hpa := hp.unique (show IsGreatest {q | wins153 d q} a from exact153 hl e ha)
  subst p
  refine ⟨a,hp,((h 1 zero_lt_one).and hu).mono (Eventually.of_forall ?_)⟩
  intro n G hG
  obtain ⟨c,hc,hf,hlink⟩ := hG.1.2.1.2.2.2
  have hca : c = a+1 := by omega
  subst c
  exact ⟨hG.2,⟨⟨hf,(hlink _ hf).mpr le_rfl⟩,fun q hh => (hlink q hh.1).mp hh.2⟩,hlink⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.last153
#print axioms PaperB.Overlap107.typical153
#print axioms PaperB.Overlap107.first153
