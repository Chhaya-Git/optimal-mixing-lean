module
public import Main146
public import Run147
public import Terminal147
public import Tight147

@[expose] public section

/-! Joint events for the fixed-degree and the uniform growing-degree results. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def rapid147 (A δ : ℝ) (n d : ℕ) (G : Network (Fin n)) : Prop :=
  starts146 d G ∧ runs147 d G ∧ lower144 A δ d G ∧
  ∀ q, Q d q ∨ 2*d < q → mixes139 G d q

def paper147 (A δ γ : ℝ) (d a b n : ℕ) (G : Network (Fin n)) : Prop :=
  rapid147 A δ n d G ∧
  (∀ q, positive137 d q → isolated137 d q γ n G) ∧
  local140 d a b n G ∧ terminal147 d a b n G

theorem rapid_of147 {G : Network (Fin n)} (hn : 0 < n)
    (hr : ∀ x, (G.nb x).card = d) (h : starts146 d G ∧ lower144 A δ d G) :
    rapid147 A δ n d G :=
  ⟨h.1,runs_of147 h.1 h.2.1,h.2,fun _ hq => palette139 hr (by simpa) h.2.1.1 hq⟩

theorem paper_of147 {G : Network (Fin n)} (hl : 10^36 ≤ log (d:ℝ))
    (e : endpoints140 d a b) (hr : rapid147 A δ n d G)
    (hi : ∀ q, positive137 d q → isolated137 d q γ n G) :
    paper147 A δ γ d a b n G := by
  have h : local140 d a b n G :=
    ⟨(isolated_components140 (hi a e.lower.1)).2,
      fun q hqa hq => (isolated_components140 (hi q (e.pos q hq hqa))).1,
      fun q hq => hr.2.2.2 q ((le_or_gt q (2*d)).imp_left (e.rapid q hq))⟩
  exact ⟨hr,hi,h,terminal_of147 hl e h⟩


theorem bounded147 (hl : 10^36 ≤ log (d:ℝ))
    (h : likely137 d (paper147 A δ γ d a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
      1-ε ≤ uniform d (fun G : Network (Fin n) =>
        paper147 A δ γ d a b n G ∧
        ∀ q, positive137 d q →
          exp (n*Draw84.rate d q-B) < Y115 q G ∧
          Y115 q G < exp (n*Draw84.rate d q+B)) := by
  obtain ⟨B,hB,h₁⟩ := tight147 hl (half_pos he)
  refine ⟨B,hB,?_⟩
  filter_upwards [h₁,h.eventually (lt_mem_nhds (by linarith only [he] :
    1-ε/2 < (1:ℝ)))] with n hn ht
  have hh : 1-ε/2 ≤ uniform d (paper147 A δ γ d a b n) := le_of_lt ht
  refine combine144 hh
    (U:=fun G : Network (Fin n) => ∀ q, positive137 d q → ¬outlier147 d q B G)
    ((umono135 d ?_).trans hn.le) ?_
  · intro G hG
    push Not at hG
    exact hG
  intro G hG hb
  refine ⟨hG,fun q hq => ?_⟩
  obtain ⟨hpos,hab⟩ := not_or.mp (hb q hq)
  have hy : 0 < Y115 q G := lt_of_le_of_ne (by rw [count135]; positivity) (Ne.symm hpos)
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_not_ge hab)
  exact ⟨(lt_log_iff_exp_lt hy).mp (by linarith only [hlo]),
    (log_lt_iff_lt_exp hy).mp (by linarith only [hhi])⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rapid_of147
#print axioms PaperB.Overlap107.paper_of147
#print axioms PaperB.Overlap107.bounded147
