module
public import Rows60

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Weight60
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L H : ℝ}

open Trim59 Local56 Next57 Raise58 Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {G : Network V} {L₀ : V → Finset C}
variable (f : LState G L₀ → ℝ) (u b : ℝ)
variable (i : C) (t : LState G L₀)

/-- Only the graph geometry, spectral weights and variance charges remain here. -/
def LocalData (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (L z : ℝ)
      (d : Space i t → ℝ),
    let m := data (value f u b i t) b
    let μ := mass b i t
    let l := act b t
    0 < L ∧ L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    regular G N ∧ separated G N ∧ weightOK G w ∧ (∀ v, l v ≤ L) ∧
    (∀ j, 0 ≤ d j) ∧
    ∃ q : Trim59.Ledger d L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      a k g R,
      ∃ (D : V → Finset V) (h v : ℝ), Directed G N D h ∧
        0 < h ∧ 0 < v ∧ 4*v ≤ q.α ∧ (∀ x, h*l x ≤ v^2) ∧
        (∀ x, ∀ y ∈ D x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1) ∧
      1 ≤ q.H ∧ (∀ j, Spectral N L q.H (d j) (fun x => M N b x j)) ∧
      ∃ e' : V → Space i t → ℝ,
        (∀ x, Mark N x (e' x)) ∧ (∀ x j, q.j j ≤ e' x j) ∧
        mean μ (marks b m.F e') ≤ q.U

theorem per {w : V → V → ℝ} {a k g : ℝ} {R : C → LState G L₀ → ℝ} (hb : 0 < b)
    (h : ∀ i t, LocalData f u b i t w a k g (R i t)) :
    Per f u b a k g w R := by
  apply Trim59.per f u b hb
  intro i t
  obtain ⟨N,L,z,d,hL₀,hL,hz,hz',hl,hN,hs,hw,hv,hd,q,D,h₁,v,hD,hh,hv₀,hq,hv₁,hd₁,
    hH,hp,e',he,hj,hU⟩ := h i t
  have eq := represent hb hL₀ hH N (actual f u b i t)
  refine ⟨N,L,z,wt N b L q.H,target N b L q.H (value f u b i t),d,hL,hz,hz',hl,hN,hw,hv,
    eq,hd,?_,q,D,h₁,v,hD,hh,hv₀,hq,hv₁,hd₁,boost N b q.H,e',legal hN hs hb hH,?_,he,hj,hU⟩
  · exact fun j => hp j _ (profile hb hL₀ hH hN hv j)
  exact fun x => ratio hb hL₀ hH N _ x (hv x)
#print axioms per
end Weight60
