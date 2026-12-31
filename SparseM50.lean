module
public import GeometricM50

@[expose] public section

/-! Uniform sparsity up to a specified fraction of the vertices, with an error tending to zero also at fixed degree. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace SparseM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

structure Params (d j : ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  min : 2 ≤ j
  fit : 4*(j:ℝ)*u ≤ d
  half : bracket d j u ≤ 1/2

def small (h : ℕ) (u : ℝ) (G : Network V) :=
  ∀ A : Finset V, A.card ≤ (Fintype.card V:ℝ)*u → A.Nonempty → G.incid A < h*A.card

lemma budget (q : Params d j u) (hs : (s:ℝ) ≤ (n:ℝ)*u) :
    4*(j*s) ≤ n*d := by
  have h : 4*((j:ℝ)*s) ≤ (n:ℝ)*d := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_left q.fit (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h

variable (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V) (q : Params d j u)
include hd hn q

lemma fixed (hs : 0 < s) (hu : (s:ℝ) ≤ (Fintype.card V:ℝ)*u) :
    uniform d (spans (V:=V) s (j*s)) ≤
      (s:ℝ)*(1/((Fintype.card V:ℝ)*u))*(1/2)^s := by
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hj := q.min
  refine (IncludeI50.bound hd hn hs (by omega) (budget q hu)).trans ?_
  refine (ScaleM50.decay q.min q.pos (by positivity) hs
    ((div_le_iff₀ hp).mpr (by rwa [mul_comm])) q.half).trans_eq ?_
  ring

theorem probability (hj : 2*j ≤ h) :
    uniform d (fun G : Network V => ¬small h u G) ≤ 2/((Fintype.card V:ℝ)*u) := by
  let S := (Finset.range (Fintype.card V+1)).filter fun s : ℕ =>
    0 < s ∧ (s:ℝ) ≤ (Fintype.card V:ℝ)*u
  have hw : ∀ G : Network V, ¬small h u G → ∃ s ∈ S, spans s (j*s) G := by
    intro G hG
    unfold small at hG
    push Not at hG
    obtain ⟨A,hA,hn',he⟩ := hG
    exact ⟨A.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),
      card_pos.mpr hn',hA⟩,A,rfl,by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ hj).trans he⟩
  refine (UnionH50.union d S (fun s => spans s (j*s)) hw).trans ?_
  refine le_trans (sum_le_sum fun s hs => fixed hd hn q (mem_filter.mp hs).2.1
    (mem_filter.mp hs).2.2) ?_
  have hp := q.pos
  exact (GeometricM50.sum S _ (by positivity)).trans_eq (by ring)

end SparseM50
#print axioms SparseM50.probability
