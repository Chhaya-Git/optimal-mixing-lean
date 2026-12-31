module
public import Residual94
public import Second94
public import Cheb94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44

variable {V C Ω : Type*} [Fintype V] [Fintype C] [DecidableEq C] [Fintype Ω]
    {G : Network V} {blank : C} {A : V → Finset C} {ℓ : ℝ} {hl : 2 ≤ ℓ}
    {P : (V → C) → V → Prop} {S : Finset V} {states : Ω → V → C}

/-- Starting uniformly from the specified family of states and applying a
centre redraw preserves averages over that family. -/
def Stationary (G : Network V) (blank : C) (A : V → Finset C) (hl : 2 ≤ ℓ)
    (S : Finset V) (states : Ω → V → C) :=
  ∀ x ∈ S, ∀ f : (V → C) → ℝ,
    (∑ ω, (actual G blank A (states ω)).kernel G hl x f) = ∑ ω, f (states ω)

/-- Distant residuals are orthogonal under stationarity alone. This uses
the redraw kernel directly, including the probability of a retained colour
staying unchanged. -/
theorem Stationary.far (h : Stationary G blank A hl S states)
    (hp : LocalEvent G P) {x y : V} (hx : x ∈ S) (hf : y ∉ near G 3 x) :
    ∑ ω, residual G blank A hl P x (states ω)*residual G blank A hl P y (states ω) = 0 := by
  let g := residual G blank A hl P y
  let f := fun s => ind (P s x)
  have hg (s : V → C) :
      (actual G blank A s).kernel G hl x (fun t => f t*g t) =
        (actual G blank A s).kernel G hl x f * g s := by
    apply avg_factor
    intro t ht
    apply residual_local blank A hl hp
    intro z hz
    apply ht
    intro hm
    exact disjoint_left.mp (far_disjoint (k:=2) hf)
      (retained_sub G _ _ (mem_toList.mp hm)) hz
  have hh := h x hx (fun t => f t*g t)
  simp only [hg] at hh
  change ∑ ω, (f (states ω) - (actual G blank A (states ω)).kernel G hl x f) *
    g (states ω) = 0
  simp only [sub_mul,sum_sub_distrib,hh,sub_self]

theorem Stationary.second (h : Stationary G blank A hl S states)
    (hp : LocalEvent G P) {d : ℕ} (hr : ∀ x, (G.nb x).card = d) :
    (∑ ω, (∑ x ∈ S, residual G blank A hl P x (states ω))^2) ≤
      (S.card:ℝ)*((d:ℝ)+1)^3*Fintype.card Ω := by
  refine local_second S (fun x ω => residual G blank A hl P x (states ω))
    (near G 3) ?_ (fun x _ ω => bound_residual G blank A hl P x (states ω))
    (fun _ hx _ _ hf => h.far hp hx hf)
  intro x _
  exact_mod_cast near_size hr 3 x

theorem Stationary.tail (h : Stationary G blank A hl S states)
    (hp : LocalEvent G P) {d : ℕ} (hr : ∀ x, (G.nb x).card = d)
    {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun ω => t < |∑ x ∈ S, residual G blank A hl P x (states ω)|).card:ℝ)
      ≤ S.card*((d:ℝ)+1)^3/t^2*Fintype.card Ω :=
  bad_states _ ht (h.second hp hr)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Stationary.far
#print axioms PaperB.Redraw93.Stationary.second
#print axioms PaperB.Redraw93.Stationary.tail
