module
public import Empirical39

@[expose] public section

/-! Universal lower tests for entropy tensorisation of proper colourings.
The graph-specific input about legal list sizes is kept separate. -/
open Finset Real Flags Flags.Secant
open scoped Classical
noncomputable section
namespace PaperB.Network
variable {V C : Type*} [Fintype V] [Fintype C] (G : Network V)

def mark (x : V) (a : C) (s : G.State C) : ℝ :=
  if s.val x = a then 1 else 0

def rename (e : Equiv.Perm C) : Equiv.Perm (G.State C) where
  toFun s := ⟨fun x ↦ e (s.val x), fun x y h ↦ e.injective.ne (s.property x y h)⟩
  invFun s := ⟨fun x ↦ e.symm (s.val x), fun x y h ↦ e.symm.injective.ne (s.property x y h)⟩
  left_inv s := Subtype.ext (funext fun x ↦ e.symm_apply_apply (s.val x))
  right_inv s := Subtype.ext (funext fun x ↦ e.apply_symm_apply (s.val x))

lemma mark_equal (x : V) (a b : C) :
    tot G.uniform (G.mark x a) = tot G.uniform (G.mark x b) := by
  let e := Equiv.swap a b
  unfold tot
  refine Fintype.sum_equiv (G.rename e)
    (fun s ↦ G.uniform s * G.mark x a s) (fun s ↦ G.uniform s * G.mark x b s) ?_
  intro s
  have h : e (s.val x) = b ↔ s.val x = a := by
    rw [← show e a = b from Equiv.swap_apply_left a b, e.injective.eq_iff]
  change G.uniform s * (if s.val x = a then 1 else 0) =
    G.uniform s * (if e (s.val x) = b then 1 else 0)
  simp_rw [h]

omit [Fintype V] in
lemma mark_sum (x : V) (s : G.State C) : ∑ a, G.mark x a s = 1 := by
  simp [mark]

omit [Fintype V] [Fintype C] in
lemma mark_nn (x : V) (a : C) (s : G.State C) : 0 ≤ G.mark x a s := by
  unfold mark
  split <;> simp

lemma marked_total [Nonempty (G.State C)] (x : V) :
    ∑ a : C, tot G.uniform (G.mark x a) = 1 := by
  unfold tot
  rw [sum_comm]
  simp_rw [← mul_sum, G.mark_sum, mul_one]
  exact G.uniform_sum

lemma marked_mass [Nonempty (G.State C)] (x : V) (a : C) :
    tot G.uniform (G.mark x a) = (Fintype.card C : ℝ)⁻¹ := by
  let : Nonempty C := ⟨a⟩
  have h := G.marked_total (C := C) x
  have e : (fun b ↦ tot G.uniform (G.mark x b)) = fun _ : C ↦ tot G.uniform (G.mark x a) :=
    funext fun b ↦ G.mark_equal x b a
  rw [e, sum_const, card_univ, nsmul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

lemma marked_entropy [Nonempty (G.State C)] (x : V) (a : C) :
    ent G.uniform (G.mark x a) = tot G.uniform (G.mark x a) * log (Fintype.card C) := by
  have hz s : plog (G.mark x a s) = 0 := by
    unfold mark
    split <;> simp [plog]
  unfold ent
  simp only [hz, mul_zero, sum_const_zero]
  simp only [plog, G.marked_mass, log_inv]
  ring

omit [Fintype V] in
lemma draw_mark (x y : V) (a : C) (s : G.State C) (h : s.val x = a) :
    G.draw y (G.mark x a) s = if y = x then ((G.legal x s).card : ℝ)⁻¹ else 1 := by
  subst a
  unfold draw
  split_ifs with hx
  · subst y
    have hsum : (∑ b ∈ G.legal x s, G.mark x (s.val x) (G.paint x s b)) = 1 := by
      rw [sum_eq_single_of_mem (s.val x) (G.current x s)]
      · simp [mark, G.paint_at (G.current x s)]
      intro b hb hne
      simp [mark, G.paint_at hb, hne]
    rw [hsum, one_div]
  · simp [mark, G.paint_off s _ (Ne.symm hx), (G.size_pos y s).ne']

lemma marked_cost (x y : V) (a : C) (u : ℝ) :
    tot G.uniform ((G.siteLaw C u y).conditionalEnt G.uniform (G.mark x a)) =
    if y = x then ∑ s, G.uniform s * (G.mark x a s * log ((G.legal x s).card)) else 0 := by
  have h := (G.siteLaw C u y).loss_eq_conditional (p := G.uniform) G.uniform_pos (G.mark x a)
  have h' := (G.siteLaw C u y).loss_eq_relative (p := G.uniform) G.uniform_pos (G.mark_nn x a)
  rw [← h, h']
  split_ifs with hy
  · subst y
    apply sum_congr rfl
    intro s _
    rw [G.avg_draw]
    by_cases h : s.val x = a
    · rw [G.draw_mark x x a s h]
      simp [mark, h]
    · simp [mark, h]
  · apply sum_eq_zero
    intro s _
    rw [G.avg_draw]
    by_cases h : s.val x = a
    · rw [G.draw_mark x y a s h]
      simp [mark, h, hy]
    · simp [mark, h]

/-- This is the tensorisation hypothesis in the output of Network.colouring. -/
def tensor (C : Type*) [Fintype C] (u K : ℝ) : Prop :=
  ∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) →
    ent G.uniform g ≤ K * ∑ x, tot G.uniform ((G.siteLaw C u x).conditionalEnt G.uniform g)

/-- Sum the tests over the possible colours. This avoids conditioning the
expected log list length at the chosen vertex on any particular colour. -/
theorem site_obstruction [Nonempty (G.State C)] {u K : ℝ} (h : G.tensor C u K) (x : V) :
    log (Fintype.card C) ≤ K * ∑ s : G.State C, G.uniform s * log ((G.legal x s).card) := by
  have h1 (a : C) := h (G.mark x a) (G.mark_nn x a)
  simp only [G.marked_entropy, G.marked_cost, sum_ite_eq', mem_univ, ↓reduceIte] at h1
  have hsum := sum_le_sum (s := univ) (fun a _ ↦ h1 a)
  rw [← sum_mul, G.marked_total, one_mul, ← mul_sum, sum_comm] at hsum
  simp_rw [← mul_sum, ← sum_mul, G.mark_sum, one_mul] at hsum
  exact hsum

private lemma sum_div {I : Type*} [Fintype I] (f : I → ℝ) (A : ℝ) :
    (∑ i, f i) / A = ∑ i, f i / A := by simp only [div_eq_mul_inv, sum_mul]

/-- The bound A on the mean list size need not bound any individual list. -/
theorem mean_obstruction [Nonempty V] [Nonempty (G.State C)] {u K A : ℝ}
    (h : G.tensor C u K) (hk : 0 ≤ K) (ha : 0 < A)
    (hs : (∑ x : V, ∑ s : G.State C, G.uniform s * ((G.legal x s).card : ℝ)) ≤
      (Fintype.card V : ℝ) * A) :
    log (Fintype.card C) ≤ K * log A := by
  have ht (x : V) (s : G.State C) :
      log ((G.legal x s).card) ≤ log A + ((G.legal x s).card : ℝ) / A - 1 := by
    have hd := log_le_sub_one_of_pos (div_pos (G.size_pos x s) ha)
    rw [log_div (G.size_pos x s).ne' ha.ne'] at hd
    linarith
  have hi (x : V) : log (Fintype.card C) ≤ K * (log A - 1 +
      (∑ s : G.State C, G.uniform s * ((G.legal x s).card : ℝ)) / A) := by
    refine (G.site_obstruction h x).trans (mul_le_mul_of_nonneg_left ?_ hk)
    calc
      _ ≤ ∑ s : G.State C, (G.uniform s * (log A - 1) +
            G.uniform s * ((G.legal x s).card : ℝ) / A) := by
        apply sum_le_sum
        intro s _
        refine (mul_le_mul_of_nonneg_left (ht x s) (G.uniform_pos s).le).trans ?_
        exact le_of_eq (by ring)
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_div, G.uniform_sum, one_mul]
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hall := sum_le_sum (s := univ) fun x _ ↦ hi x
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← sum_div] at hall
  have hsl := (div_le_iff₀ ha).mpr hs
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_left hsl hk]

/-- A single colouring tests tensorisation by the sum of logarithms of
its legal list sizes. This can differ greatly from the uniform average. -/
theorem atom_obstruction (s : G.State C) {u K : ℝ} (h : G.tensor C u K) :
    log (Fintype.card (G.State C)) ≤ K * ∑ x : V, log ((G.legal x s).card) := by
  let g : G.State C → ℝ := fun i ↦ if i = s then 1 else 0
  have hg : ∀ i, 0 ≤ g i := by intro i; unfold g; split <;> simp
  have hm : ent G.uniform g = G.uniform s * log (Fintype.card (G.State C)) := by
    have hz i : plog (g i) = 0 := by unfold g; split <;> simp [plog]
    unfold ent
    simp only [hz, mul_zero, sum_const_zero]
    simp [tot, g, uniform, plog]
  have ha (x : V) : (G.siteLaw C u x).avg G.uniform g s = ((G.legal x s).card : ℝ)⁻¹ := by
    unfold Update.avg Update.w
    rw [G.row_mass, sum_eq_single s]
    · have hs := (G.uniform_pos s).ne'
      have hp := (G.size_pos x s).ne'
      simp only [g, ↓reduceIte, mul_one]
      field_simp
    · intro t _ hne
      simp [g, hne]
    · simp
  have hc x : tot G.uniform ((G.siteLaw C u x).conditionalEnt G.uniform g) =
      G.uniform s * log ((G.legal x s).card) := by
    rw [← (G.siteLaw C u x).loss_eq_conditional (p := G.uniform) G.uniform_pos g,
      (G.siteLaw C u x).loss_eq_relative (p := G.uniform) G.uniform_pos hg, sum_eq_single s]
    · simp [ha, g]
    · intro t _ hne
      simp [g, hne]
    · simp
  have ht := h g hg
  simp_rw [hm, hc, ← mul_sum] at ht
  rw [mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (G.uniform_pos s)

end PaperB.Network
