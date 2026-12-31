module
public import Near119
public import Far119

@[expose] public section

/-! Exact symmetry of the two peaks holds even after changing the word weights, provided words remain supported on allowed types. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}

theorem directed_flip119 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i, i ∉ N i) (ht : ∀ e, ‖t e‖ = 1)
    (a b : C) (h : b ∈ N a) :
    directed118 N (-t) a b = -directed118 N t a b := by
  obtain ⟨⟨e,u⟩,he⟩ := label_range118 hs hn h
  have hi := directed_at118 t e
  have hj := directed_at118 (-t) e
  cases u
  · change e.val = (a,b) at he
    rw [he] at hi hj
    exact hj.trans (congrArg Neg.neg hi.symm)
  change e.val.swap = (a,b) at he
  have hk : e.val = (b,a) := by rw [←Prod.swap_swap e.val,he]; rfl
  rw [hk] at hi hj
  have ht' (i) : ‖(-t) i‖ = 1 := by simp [ht]
  have h₁ := directed_neg118 ht a b
  have h₂ := directed_neg118 ht' a b
  change directed118 N t b a = t e at hi
  change directed118 N (-t) b a = -(t e) at hj
  rw [hi] at h₁
  rw [hj,mul_neg] at h₂
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp ((ht e).trans_ne one_ne_zero))
  rw [neg_mul,h₁]
  exact neg_eq_iff_eq_neg.mp h₂

theorem parity119 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i, i ∉ N i) (hm : Law μ)
    (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a)
    (ht : ∀ e, ‖t e‖ = 1) :
    series118 N μ (-t) = (-1:ℂ)^d * series118 N μ t := by
  have ht' (i) : ‖(-t) i‖ = 1 := by simp [ht]
  rw [series_eq118 _ ht',series_eq118 _ ht,char118,char118,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rcases (hm.nn p).eq_or_lt with h|h
  · simp [←h]
  have hf (i) (_ : i ∈ univ) := directed_flip119 hs hn ht _ _ (hl p.1 p.2 h i)
  rw [wordPhase118,wordPhase118,prod_congr rfl hf,prod_neg,card_univ,Fintype.card_fin]
  ring

theorem parity_pow119 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i, i ∉ N i) (hm : Law μ)
    (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a)
    (ht : ∀ e, ‖t e‖ = 1) {n : ℕ} (he : Even (n*d)) :
    series118 N μ (-t)^n = series118 N μ t ^n := by
  rw [parity119 hs hn hm hl ht,mul_pow,←pow_mul,mul_comm d n,he.neg_one_pow,one_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.directed_flip119
#print axioms PaperB.Overlap107.parity119
#print axioms PaperB.Overlap107.parity_pow119
