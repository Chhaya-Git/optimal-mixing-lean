module
public import Rounds98
public import BatchSparse98
public import BatchProgress98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable {p : ℝ} {E : Finset V} [DecidableEq C]

def first98 (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S U W : Finset V) : Prop :=
  ∀ x ∈ U \ W, ∃ M, suitable blank b A 4 x M ∧ blockers G s x M ⊆ S \ U

def early98 [Fintype V] (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S : Finset V) (ℓ : ℝ) : Prop :=
  ∃ E D : Finset V, E ⊆ S ∧ D ⊆ E ∧ (D.card:ℝ) ≤ Fintype.card V/ℓ^10 ∧
    first98 G blank b A s S S E ∧ first98 G blank b A s S E D

def seq98 (G : Network V) (p : ℝ) (S E D : Finset V) : ℕ → Finset V
  | 0 => S
  | 1 => E
  | i+2 => rounds98 G p D i

theorem seq98_nested (hE : E ⊆ S) (hD : D ⊆ E) (i : ℕ) :
    seq98 G p S E D (i+1) ⊆ seq98 G p S E D i := by
  match i with
  | 0 => exact hE
  | 1 => exact hD
  | j+2 => exact rounds98_sub G p D j

theorem seq98_first (h₁ : first98 G blank b A s S S E)
    (h₂ : first98 G blank b A s S E D) (i : ℕ) (hi : i < 2) :
    first98 G blank b A s S (seq98 G p S E D i) (seq98 G p S E D (i+1)) := by
  interval_cases i
  · exact h₁
  · exact h₂

theorem seq98_later (i : ℕ) (hi : 2 ≤ i) (_hi' : i < 12)
    (x : V) (hx : x ∈ seq98 G p S E D i \ seq98 G p S E D (i+1)) :
    ((G.nb x ∩ seq98 G p S E D i).card:ℝ) ≤ p/2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact rounds98_deleted (S:=D) (i:=j) hx

variable [Fintype V]

theorem serial98 {R : Finset V} (hs : SparseM50.small 4 (1/(d:ℝ)^3) G)
    (hd : 1 ≤ (d:ℝ)) (hp : 6 ≤ p) (hr : (R.card:ℝ) ≤ Fintype.card V/(d:ℝ)^9) :
    ∀ W ⊆ R, W.Nonempty → ∃ x ∈ W, ((G.nb x ∩ W).card:ℝ) ≤ p/2 := by
  have h₁ : (R.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3 := by
    refine hr.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (zero_lt_one.trans_le hd) _) (pow_le_pow_right₀ hd (by decide)))
  intro W hw hn
  obtain ⟨x,hx,hdeg⟩ := degeneracy G R (sparse_all98 hs h₁) W hw hn
  have h₂ : ((G.nb x ∩ W).card:ℝ) ≤ 3 := by
    exact_mod_cast (show (G.nb x ∩ W).card ≤ 3 by omega)
  exact ⟨x,hx,by linarith only [h₂,hp]⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.seq98_nested
#print axioms PaperB.Clear97.seq98_first
#print axioms PaperB.Clear97.seq98_later
#print axioms PaperB.Clear97.serial98
