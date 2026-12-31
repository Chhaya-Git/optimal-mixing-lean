module
public import GeometryG50

@[expose] public section

namespace PaperB.Redraw93
open Real EnsembleY50

/-- Bound the number of vertices in triangles tightly enough to discard
all their neighbours. The constant is 9 · 36³ from the rooted count. -/
theorem triangles94 {V : Type*} [Fintype V] {d : ℕ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V) :
    uniform d (fun G : Network V =>
      ¬ ((d:ℝ)*Rare44.mass (RegularB50.triangle G) ≤
        Fintype.card V / ((d:ℝ)*(log d)^2))) ≤
      419904*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := zero_lt_one.trans hd'
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hl₀ : 0 < log (d:ℝ) := zero_lt_one.trans_le hl'
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,exp_log hd₀,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  have hn₀ := H.hn
  have h := GeometryG50.triangles H
    (show 0 < (Fintype.card V:ℝ)/((d:ℝ)*(log d)^2)/(d:ℝ) by positivity)
  simp only [div_lt_iff₀' hd₀, ← not_le] at h
  refine h.trans_eq ?_
  norm_num [SizeG50.cost, EdgesG50.scale]
  field_simp
  ring

end PaperB.Redraw93
#print axioms PaperB.Redraw93.triangles94
