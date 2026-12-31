module
public import SparseM50

@[expose] public section

/-! The two fixed density thresholds for small induced subgraphs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace TinyM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

open SparseM50
variable (H : Data n d ℓ)
include H

lemma order : 8*(d+1) ≤ n := by
  have h : 8*((d:ℝ)+1) ≤ n := by
    nlinarith [H.hl,H.high,H.graph]
  exact_mod_cast h

lemma two : Params d 2 (1/(d:ℝ)^3) := by
  have hd := H.hd
  have hd' : 10^6 ≤ (d:ℝ) := by linarith [H.min,H.high]
  refine ⟨by positivity,by decide,?_,?_⟩
  · norm_num
    field_simp
    linarith [le_self_pow₀ (by linarith : 1 ≤ (d:ℝ)) (by decide : 4 ≠ 0)]
  unfold bracket
  push_cast
  field_simp
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
  linarith

lemma six : Params d 6 (1/(d:ℝ)^2) := by
  have hd := H.hd
  have hd' : 10^6 ≤ (d:ℝ) := by linarith [H.min,H.high]
  refine ⟨by positivity,by decide,?_,?_⟩
  · norm_num
    field_simp
    linarith [le_self_pow₀ (by linarith : 1 ≤ (d:ℝ)) (by decide : 3 ≠ 0)]
  unfold bracket
  push_cast
  field_simp
  have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 7
  linarith [le_self_pow₀ (by linarith : 1 ≤ (d:ℝ)) (by decide : 4 ≠ 0)]

end TinyM50
#print axioms TinyM50.two
#print axioms TinyM50.six
