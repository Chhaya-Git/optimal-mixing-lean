module
public import Graph65
public import UpperX50
public import WeightsU50

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Join66
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}
variable {a w u r ℓ m C₀ P R t j : ℝ}

lemma test [Nonempty V] (h : CutsC50.Lower G ℓ 1024) (k : UpperX50.Upper G ℓ 1024) :
    Rows63.Cuts G (exp ℓ / Fintype.card V) (1024*ℓ) := by
  apply Stable65.box
  intro S T
  have e := h S T
  have b := k S T
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [e,b]

theorem regular [Nonempty V] (h : CutsC50.Lower G ℓ 1024) (k : UpperX50.Upper G ℓ 1024)
    (v : Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V)) (hc : 0 ≤ C₀) (hl : 1 ≤ ℓ) :
    Data G ℓ C₀ (exp ℓ / Fintype.card V) (1024*ℓ)
      (5000*ℓ*Fintype.card V / exp ℓ) (70000*ℓ) 2 := by
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hl₀ : 0 < ℓ := by linarith
  refine ⟨v,test h k,⟨by positivity,hc,hl₀.le,by positivity,by positivity,
    by positivity,by norm_num⟩,?_,?_⟩ <;> field_simp <;> linarith
#print axioms regular

end Join66
