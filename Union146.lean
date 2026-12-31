module
public import Size146
public import Decay146
public import Reserve146
public import Cost146
public import Main145

@[expose] public section

/-! One graph event controls the skipped vertices for all palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1100000

def test146 (d q : ℕ) (ℓ : ℝ) :=
  0 < q ∧ q ≤ 2*d ∧ (d:ℝ)/q ≤ ℓ-2*log ℓ+log 2+1/10

def few146 (d n : ℕ) (ℓ : ℝ) (G : Network (Fin n)) :=
  ∀ q, test146 d q ℓ → (skipped145 G (q - 4*⌈(exp (ℓ/4))^3⌉₊)).card <
    2*⌈(n:ℝ)/exp (ℓ/4)⌉₊

theorem union146 {d n : ℕ} {ℓ : ℝ} (hd : (d:ℝ) = exp ℓ)
    (hl : 10^36 ≤ ℓ) (hn : (d:ℝ)^6 ≤ n) (he : Even (n*d)) :
    EnsembleY50.uniform d (fun G : Network (Fin n) => ¬few146 d n ℓ G) ≤ (d:ℝ)/n := by
  let r := ⌈(n:ℝ)/exp (ℓ/4)⌉₊
  let k := fun q : ℕ => q - 4*⌈(exp (ℓ/4))^3⌉₊
  let S := (range (2*d+1)).filter (fun q => test146 d q ℓ)
  let E := fun q (G : Network (Fin n)) => 2*r ≤ (skipped145 G (k q)).card
  obtain ⟨hp,hn',hr,hr',ha,hb,hc⟩ := size146 (r:=r) hd hl hn rfl
  have hℓ : 1000 ≤ ℓ := by linarith only [hl]
  have hsub (G : Network (Fin n)) (h : ¬few146 d n ℓ G) : ∃ q ∈ S, E q G := by
    unfold few146 at h
    push Not at h
    obtain ⟨q,hq,hg⟩ := h
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq.2.1),hq⟩,hg⟩
  have hsingle (q : ℕ) (h : q ∈ S) :
      EnsembleY50.uniform d (E q) ≤ exp (-0.1*ℓ*r) := by
    obtain ⟨_,h₀,_,hw⟩ := mem_filter.mp h
    obtain ⟨hk,_,hu⟩ := reserve146 (k:=k q) hd hl h₀ hw rfl
    exact (skip_tail145 (k:=k q) hp (by omega) hr hn' he).trans
      (decay146 hℓ ha hb (by unfold missPrice145; positivity) (cost146 hd hl hk hu))
  refine (UnionH50.union d S E hsub).trans ((sum_le_sum hsingle).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ ((palettes146 hℓ hd hr').trans hc)
  have hs : S.card ≤ 2*d+1 := (card_filter_le _ _).trans_eq (card_range _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (exp_pos _).le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.union146
