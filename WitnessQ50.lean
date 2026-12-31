module
public import ScatterQ50

@[expose] public section

/-! Convert a graph witness to a row witness and exclude only the source classes with excessive empirical mass. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace WitnessQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open PaletteQ50 LawL50 OrdersA50 SourceQ50 ScatterQ50 HitsQ50 CountA50

def choices (G : Network V) (B : Finset C) (σ : V → C) (v : V) :=
  B.filter fun i => ∀ y ∈ G.nb v, σ y ≠ i

def event (B : Finset C) (σ : V → C) (d k : ℕ) (u p b ℓ : ℝ) (G : Network V) :=
  G.proper σ ∧ Centred45.residual G d ∧
    u*Fintype.card V ≤ (inside σ B).card ∧
    (inside σ B).card ≤ (b-slack ℓ)*Fintype.card V ∧
    p*Fintype.card V < mass (fun v => (choices G B σ v).card ≤ k)

omit [Fintype C] in
lemma legal (o : Ordered X d) (v : V) :
    choices o.1.1 B σ v = vacant B (labels σ o v) := by
  ext i
  rw [choices,vacant,mem_filter,mem_filter]
  refine and_congr_right fun _ => ⟨fun h j _ => h _ (adjacent o v j),?_⟩
  intro h y hy
  obtain ⟨j,rfl⟩ := (OrdersA50.range o _ _).mp hy
  exact h j (mem_univ j)

lemma difference (B : Finset C) (σ : V → C) (r : Rows V C d) (k : ℕ) (b : ℝ) :
    mass (fun v => short B k (r v)) ≤
      RowsQ50.count B b (fun v => z (matrix σ r) (σ v)) k r +
        (inside σ (excess (matrix σ r) B b)).card := by
  let Y := inside σ (excess (matrix σ r) B b)
  have ht : ∑ v, ind (v ∈ Y) = (Y.card:ℝ) := by
    simpa [Rare44.mass] using (mass_eq_card (fun v => v ∈ Y))
  rw [← ht,RowsQ50.count,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have hv : v ∈ Y ↔ b < hit B (z (matrix σ r) (σ v)) := by
    simp only [SourceQ50.mem,excess,mem_filter,mem_univ,true_and,Y]
  rcases le_or_gt (hit B (z (matrix σ r) (σ v))) b with he|he
  · simp [ind,hv,he,not_lt.mpr he]
  rw [ind_pos (hv.mpr he)]
  unfold ind
  split_ifs <;> norm_num

lemma bad (H : Data (Fintype.card V) d ℓ) (h : ∀ G ∈ X, event B σ d k u p b ℓ G)
    (hr : r ∈ arrays X σ d) :
    (p-allowance ℓ)*Fintype.card V <
      RowsQ50.count B b (fun v => z (matrix σ r) (σ v)) k r := by
  obtain ⟨⟨o,rfl⟩⟩ := occurs.mp hr
  obtain ⟨_,hs,_,ht,hp⟩ := h _ o.1.2
  simp only [legal o] at hp
  have he := difference B σ (labels σ o) k b
  unfold short at he
  linarith only [he,hp,ScatterQ50.small H o hs ht]

lemma heavy (h : ∀ G ∈ X, event B σ d k u p b ℓ G)
    (hm : Fintype.card V*d = 2*m) (hr : r ∈ arrays X σ d) :
    DiagonalQ50.heavy (matrix σ r) m B u := by
  obtain ⟨⟨o,rfl⟩⟩ := occurs.mp hr
  have hn : (Fintype.card V:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast hm
  rw [DiagonalQ50.heavy,SourceQ50.marginal,← hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ o.1.2).2.2.1 (Nat.cast_nonneg _)

end WitnessQ50
#print axioms WitnessQ50.bad
#print axioms WitnessQ50.heavy
