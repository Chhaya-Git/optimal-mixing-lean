module
public import Inputs72

@[expose] public section
/-! A bounded-outdegree deletion, with cost 10. Uses the unchanged
spectral argument of Stable65, including its pinned-graph comparison. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignStable103
open Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}

open Raise58 Next57 Lift52 Independent44
variable {C : Type*} {A : V → Finset C} {i : C} {t₀ : LState (cut G X) A} {b : ℝ}

/-- Large star marginals on a linear set, with explicit numerical allowances. -/
def Large (S : Finset V) (X : Finset V) (d a H : ℝ) (p : V → ℝ) :=
  Disjoint S X ∧ ∃ t z : ℝ,
    0 < t ∧ 0 ≤ z ∧ H ≤ t*z ∧
    3*t ≤ d/(Fintype.card V:ℝ)*S.card ∧
    100*d*S.card+t*(2*10*Fintype.card V) ≤ (a-X.card)*t^2 ∧
    ∀ y ∈ S, z ≤ p y

theorem rich (g : Directed (cut G X) N D 10) (spec : Centred45.residual G d)
    (k : regular (cut G X) N) (hb : 0 < b) (s : Space i t₀)
    {S : Finset V} (p : Large S X d a H (fun y => Local56.P b y s)) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ a ∧ ∀ x ∉ Y, H ≤ M N b x s := by
  obtain ⟨hs,t,z,ht,hz,hH,hm,hv,hu⟩ := p
  obtain ⟨Y,hy,h₁⟩ := centres S hs spec g (by norm_num) ht hm hv
  refine ⟨Y,hy,fun x hx => ?_⟩
  refine le_trans hH ((mul_le_mul_of_nonneg_right (h₁ x hx) hz).trans ?_)
  unfold CutsC50.count
  rw [← nsmul_eq_mul,←sum_const]
  refine le_trans (sum_le_sum (fun y h => hu y (mem_inter.mp h).2)) ?_
  exact le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun y _ _ => nnP hb y s)) (sum_bound k hb x s)
def Estimate (ℓ C₀ R j a j₀ d L H u : ℝ) (s : Space i t₀) (b : ℝ) :=
  Price ℓ C₀ R j 10 L u ∨
    (∃ v z, 0 < z ∧ j₀*L ≤ z^2 ∧ v+2*z ≤ u ∧ Price ℓ C₀ R j 10 (L/H) v) ∧
    (∃ S, Large S X d a H (fun y => Local56.P b y s))

variable {j₀ : ℝ}

theorem spectrum (g : Directed (cut G X) N D 10) (spec : Centred45.residual G d)
    (k : regular (cut G X) N) (hb : 0 < b) (s : Space i t₀)
    (e : Data G ℓ C₀ r R P j 10) (hL : 0 < L) (hH : 0 < H)
    (hj₀ : 0 < j₀) (hs : few G a j₀)
    (hs₀ : Estimate ℓ C₀ R j a j₀ d L H u s b) :
    Pale61.Bound N L H u (fun x => M N b x s) := by
  refine consequence g e ?_ hH hL
  rcases hs₀ with u₀|⟨⟨v,z,hz,hb₀,hz₀,hp⟩,S,hS⟩
  · exact Or.inl u₀
  obtain ⟨Y,hy,hr⟩ := SignStable103.rich g spec k hb s hS
  have sub : ∀ x, N.nb x ⊆ G.nb x :=
    fun x _ a => ((mem_cut G).mp (g.keep x a)).2.2
  obtain ⟨D',hd'⟩ := sparse_edges sub hj₀.le (hs Y hy)
  exact Or.inr ⟨D',Y,v,j₀,z,hd',hj₀,hz,hb₀,hz₀,hp,hr⟩
end SignStable103
end
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignJoin103
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}
variable {a w u r ℓ m C₀ P R t j : ℝ}

theorem regular [Nonempty V] (h : CutsC50.Lower G ℓ 1024) (k : UpperX50.Upper G ℓ 1024)
    (v : Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V)) (hc : 0 ≤ C₀) (hl : 1 ≤ ℓ) :
    Data G ℓ C₀ (exp ℓ / Fintype.card V) (1024*ℓ)
      (5000*ℓ*Fintype.card V / exp ℓ) (70000*ℓ) 10 := by
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hl₀ : 0 < ℓ := by linarith
  refine ⟨v,Join66.test h k,⟨by positivity,hc,hl₀.le,by positivity,by positivity,
    by positivity,by norm_num⟩,?_,?_⟩ <;> field_simp <;> linarith
end SignJoin103
#print axioms SignStable103.rich
#print axioms SignStable103.spectrum
#print axioms SignJoin103.regular
