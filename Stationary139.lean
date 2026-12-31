module
public import Main137

@[expose] public section

/-! Stationarity of the uniform colouring law and a converse from total variation
mixing to connectivity of the recolouring graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter Flags.Secant
variable {V C : Type} [Fintype V] [Fintype C] {G : Network V}

def flag139 (A : Finset (G.State C)) (t : G.State C) : ℝ := if t ∈ A then 1 else 0

theorem stationary139 (hn : 0 < Fintype.card V) (k : ℕ) (f : G.State C → ℝ) :
    (∑ t, G.uniform t * G.heat^[k] f t) = ∑ t, G.uniform t * f t := by
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := Walk.step_symmetric G.uniform (G.siteLaw C 0) (G.heat^[k] f) (fun _ => 1)
    rw [Walk.step_one G.uniform_pos, G.step_eq] at h
    simp only [pair,mul_one] at h
    exact h.trans ih

theorem tv139 (hn : 0 < Fintype.card V) (k : ℕ) (s : G.State C)
    (A : Finset (G.State C)) {B : ℝ}
    (h : ∀ t : G.State C, |G.heat^[k] (flag139 A) s - G.heat^[k] (flag139 A) t| ≤ B) :
    |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ B := by
  let : Nonempty (G.State C) := ⟨s⟩
  let g := G.heat^[k] (flag139 A)
  have hs : (∑ t, G.uniform t * g t) = ∑ t ∈ A, G.uniform t := by
    unfold g
    rw [stationary139 hn k (flag139 A)]
    simp only [flag139,mul_ite,mul_one,mul_zero,←sum_filter]
    rw [show univ.filter (fun t => t ∈ A) = A by ext; simp]
  have hx : (∑ t, G.uniform t * (g s - g t)) = g s - ∑ t ∈ A, G.uniform t := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,G.uniform_sum,one_mul,hs]
  change |g s - ∑ t ∈ A, G.uniform t| ≤ B
  rw [←hx]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ t : G.State C, G.uniform t * B := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul,abs_of_pos (G.uniform_pos t)]
      exact mul_le_mul_of_nonneg_left (h t) (G.uniform_pos t).le
    _ = B := by rw [←sum_mul,G.uniform_sum,one_mul]

theorem unreachable139 (k : ℕ) {s t : G.State C}
    (h : ¬Relation.ReflTransGen (G.move univ) s t) :
    G.heat^[k] (flag139 {t}) s = 0 := by
  induction k generalizing s with
  | zero =>
    have hn : s ≠ t := by rintro rfl; exact h .refl
    simp [flag139,hn]
  | succ k ih =>
    rw [Function.iterate_succ_apply',Network.heat]
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro x _
    rw [Network.draw]
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro a ha
    exact ih (fun hp => h (.head ⟨x,mem_univ x,a,ha,rfl⟩ hp))

theorem connected139 (h : ∀ (s : G.State C) (A : Finset (G.State C)),
    Tendsto (fun k => |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t|) atTop (nhds 0))
    (s t : G.State C) : Relation.ReflTransGen (G.move univ) s t := by
  by_contra hn
  obtain ⟨k,hk⟩ := ((h s {t}).eventually (gt_mem_nhds (G.uniform_pos t))).exists
  rw [unreachable139 k hn,sum_singleton,zero_sub,abs_neg,abs_of_pos (G.uniform_pos t)] at hk
  exact lt_irrefl _ hk

theorem reachable_fixed139 (hn : 0 < Fintype.card V) (k : ℕ) (s : G.State C) :
    let A := univ.filter (Relation.ReflTransGen (G.move univ) s)
    G.heat^[k] (flag139 A) = flag139 A := by
  intro A
  have he : G.heat (flag139 A) = flag139 A := by
    funext t
    have hd (x : V) : G.draw x (flag139 A) t = flag139 A t := by
      have h (a : C) (ha : a ∈ G.legal x t) : flag139 A (G.paint x t a) = flag139 A t := by
        have h₁ : G.move univ t (G.paint x t a) := ⟨x,mem_univ _,a,ha,rfl⟩
        have h₂ : G.move univ (G.paint x t a) t := by
          rw [← G.edge_eq 0]
          exact ⟨x,mem_univ _,(G.paint_pin x t a).symm,
            (Real.sqrt_pos.mpr (G.rate_pos 0 x (G.paint x t a))).ne'⟩
        have hr : G.paint x t a ∈ A ↔ t ∈ A := by
          simp only [A,mem_filter,mem_univ,true_and]
          exact ⟨fun p => p.tail h₂,fun p => p.tail h₁⟩
        simp only [flag139,hr]
      rw [Network.draw,sum_congr rfl h,sum_const,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (G.size_pos x t).ne'
    simp only [Network.heat,hd,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : 0 < (Fintype.card V : ℝ)).ne'
  exact Function.iterate_fixed he k

theorem connected_once139 (hn : 0 < Fintype.card V) {k : ℕ} {B : ℝ}
    (hB : B < 1/2) (h : ∀ (s : G.State C) (A : Finset (G.State C)),
      |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ B)
    (s t : G.State C) : Relation.ReflTransGen (G.move univ) s t := by
  by_contra ht
  let A := univ.filter (Relation.ReflTransGen (G.move univ) s)
  have hs : s ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have h₁ := (abs_le.mp (h s A)).2
  have h₂ := (abs_le.mp (h t A)).1
  have h₃ : t ∉ A := fun e => ht (mem_filter.mp e).2
  have hf : G.heat^[k] (flag139 A) = flag139 A := reachable_fixed139 hn k s
  rw [hf,flag139,ite_eq_left hs] at h₁
  rw [hf,flag139,ite_eq_right h₃] at h₂
  linarith

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reachable_fixed139
#print axioms PaperB.Overlap107.connected_once139
#print axioms PaperB.Overlap107.stationary139
#print axioms PaperB.Overlap107.tv139
#print axioms PaperB.Overlap107.unreachable139
#print axioms PaperB.Overlap107.connected139
