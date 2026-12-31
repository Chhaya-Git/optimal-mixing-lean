module
public import Upper130
public import Local130
public import Plant130
public import Condition130

@[expose] public section

/-! The sharp upper estimate on the two central local means and only the disjoint planted counts suffice. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem pass_upper130 {d q : ℕ} {f g : ℕ → ℝ} (hu : upper130 d q g)
    (ht : Tendsto (fun n => f n - g n) (evenSizes115 d) (nhds 0)) :
    upper130 d q f := by
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  filter_upwards [hu a ha,ht.eventually (gt_mem_nhds (sub_pos.mpr hab))] with n hn he
  change f n - g n < b - a at he
  linarith

theorem many_if130 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → directed130 d q ε →
      ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
  obtain ⟨δ₁,h₁,h⟩ := many_if125 hq hl hb hs
  obtain ⟨δ₂,h₂,h'⟩ := local_ratio130 hq hl hb hs
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro ε he hε ht
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hε
  have hd : 0 < d := by have := spare114 hq hl hb; omega
  exact h ε he he₁ (sharp130 (scale_of_band hq hl rfl rfl hb) hd
    (pass_upper130 hu (h' ε he he₂)) ht)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pass_upper130
#print axioms PaperB.Overlap107.many_if130
