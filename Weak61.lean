module
public import Oriented61

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Pale61
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

def Weak (G : Network V) (L d : ℝ) :=
  ∀ p : V → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ^2 ≤ L) → (∀ x, row G p x ≤ L) →
    ∀ f, -d * (∑ x, f x ^ 2) ≤ Q (adj G p) f

omit [Fintype V] in
lemma narrow (h : Profile G L H K p) (hh : 0 < H) (hL : 0 ≤ L)
    (hx : ∀ x ∉ X, H ≤ K x) :
    (∀ x, 0 ≤ restrict X p x) ∧ (∀ x, restrict X p x ^2 ≤ L/H) ∧
    (∀ x, row G (restrict X p) x ≤ L/H) := by
  refine ⟨fun x => ite_nonneg le_rfl (h.1 x),?_,?_⟩
  · intro x
    by_cases a : x ∈ X
    · simpa [restrict,a] using div_nonneg hL hh.le
    rw [restrict,ite_eq_right a,le_div_iff₀ hh]
    exact (h.2.2.2 _ (hx x a)).1
  intro x
  by_cases a : x ∈ X
  · simpa [row,restrict,a] using div_nonneg hL hh.le
  rw [le_div_iff₀ hh]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hh.le) (h.2.2.2 _ (hx x a)).2
  unfold row
  rw [show restrict X p x = p x from ite_eq_right a]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (sq_nonneg _)
  by_cases b : y ∈ X
  · simpa [restrict,b] using sq_nonneg (p y)
  simp [restrict,b]

def Bound (G : Network V) (L H d : ℝ) (K : V → ℝ) :=
  Weak G L d ∨ ∃ (D : V → Finset V) (X : Finset V) (u h z : ℝ),
    Directed G (cut G X) D h ∧ 0 < h ∧ 0 < z ∧ h*L ≤ z^2 ∧ u+2*z ≤ d ∧
    Weak G (L/H) u ∧ ∀ x ∉ X, H ≤ K x

theorem consequence (h : Bound G L H d K) (hh : 0 < H) (hL : 0 ≤ L) :
    Spectral G L H d K := by
  intro p hp f
  rcases h with h|⟨D,X,u,r,v,g,hr,hv,hb,he,hw,hx⟩
  · exact h p hp.1 hp.2.1 hp.2.2.1 f
  obtain ⟨ha,hu,hg⟩ := narrow hp hh hL hx
  have m := hw _ ha hu hg f
  rw [←cut_form] at m
  linarith only [m,oriented g p f hp.2.2.1 hr hv hb,
    mul_le_mul_of_nonneg_right he (sum_nonneg (s:=univ) (fun x _ => sq_nonneg (f x)))]
#print axioms consequence

end Pale61
