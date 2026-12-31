module
public import Ledger59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

open Local56 Next57 Raise58 Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {G : Network V} {L₀ : V → Finset C}
variable (f : LState G L₀ → ℝ) (u b : ℝ)
variable (i : C) (t : LState G L₀)

/-- Only the graph geometry, spectral weights and variance charges remain here. -/
def LocalData (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (L z : ℝ)
      (p r : Space i t → V → ℝ) (d : Space i t → ℝ),
    let m := data (value f u b i t) b
    let μ := mass b i t
    let l := act b t
    L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    regular G N ∧ weightOK G w ∧ (∀ v, l v ≤ L) ∧
    (∀ j x, p j x * r j x = l x * m.b j x) ∧
    (∀ j, 0 ≤ d j) ∧
    (∀ j f, -(d j) * (∑ x, f x ^ 2) ≤ Star53.Q (adj N (p j)) f) ∧
    ∃ q : Trim59.Ledger d L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      a k g R,
      ∃ (D : V → Finset V) (h v : ℝ), Directed G N D h ∧
        0 < h ∧ 0 < v ∧ 4*v ≤ q.α ∧ (∀ x, h*l x ≤ v^2) ∧
        (∀ x, ∀ y ∈ D x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1) ∧
      ∃ w' e' : V → Space i t → ℝ,
        (∀ x, Allowed N b q.H x (w' x)) ∧ (∀ x, Ratio N b x (w' x) p r) ∧
        (∀ x, Mark N x (e' x)) ∧ (∀ x j, q.j j ≤ e' x j) ∧
        mean μ (marks b m.F e') ≤ q.U

theorem per {w : V → V → ℝ} {a k g : ℝ} {R : C → LState G L₀ → ℝ} (hb : 0 < b)
    (h : ∀ i t, LocalData f u b i t w a k g (R i t)) :
    Per f u b a k g w R := by
  intro i t
  obtain ⟨N,L,z,p,r,d,hL,hz,hz',hl,hN,hw,hv,hw',hd,hp,q,D,h,v,hD,hh,hv₀,hq,hv₁,hd₁,w',e',ha,hr,he,hj,hU⟩ := h i t
  let m := data (value f u b i t) b
  have c := matched f u i t hb hN.1 hv hL
  have s : m.Spatial (act b t) N L p r d :=
    ⟨hw',fun j x => bounded hb (hv x) (mem_insert_self _ _) j,hd,hp⟩
  have e := signed m (act b t) c (actual f u b i t) (projection N hb _) hL hz hz' hl s
  have inc := residual f u i t hN hb hw (fun x => (hv x).trans (by linarith))
  have h₁ := cost f u i t hN hb q.pos.1 q.pos.2.1 (by linarith) hv ha
    (fun x => show Mark N x (fun _ => (1:ℝ)) from
      ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ => zero_le_one,fun _ => le_rfl⟩)
      hw hr hw' (j:=fun _ => 1) (fun _ _ => le_rfl)
  unfold marks at h₁
  simp only [one_mul] at h₁
  have h₂ := cost f u i t hN hb q.pos.1 q.pos.2.1 (by linarith) hv ha he hw hr hw' hj
  have y := sparse hb (actual f u b i t) hD (far_ok hw) hh hv₀ hv₁ hd₁
  simp_rw [to_diff] at y
  have hcost := Trim59.settle c.background hL hz inc q
    (y.trans (mul_le_mul_of_nonneg_right hq (add_nonneg q.nn.1 q.nn.2.1))) h₁
    (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num)) le_rfl))
  have hJ : av b i t (J f u i) = mean (mass b i t) (m.J (act b t) G) := by
    rw [field_J f u b i t hb]
    rfl
  have hE : av b i t (E f u b i) = mean (mass b i t) (m.E (act b t)) := by
    rw [field_E f u b i t hb]
    rfl
  rw [hJ,hE,field_H f u b i t hb,field_H f u b i t hb]
  linarith! only [e,hcost]
#print axioms per
end Trim59
