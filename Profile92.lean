module
public import Events92
public import Dichotomy92
public import Rare92
public import Scale92
public import Family92

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset Penalty87 EdgesT50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

def threshold (K f ℓ : ℝ) := exp (-K-1)*f/128*ℓ^2

structure Scale (d : ℕ) (r ℓ K f : ℝ) : Prop where
  hl : K ≤ ℓ
  hK : 2 ≤ K
  hr : 0 ≤ r
  hr' : r ≤ ℓ
  hf : 0 < f
  hbig : 10^8 ≤ (K-1)*f
  hscale : ℓ^2/4 ≤ d*exp (-r)
  hroom : 8*(r+K) ≤ d*f
  hprice : 120000*ℓ ≤ threshold K f ℓ

def eligible (d : ℕ) (r f : ℝ) (c : V → α) (blank : α) (F : Finset V) : Prop :=
  (∑ i ∈ univ.erase blank, mass d c univ i) ≤ (univ.erase blank).card*r ∧
  2*((d:ℝ)*f/4) ≤ ∑ i ∈ univ.erase blank, mass d c F i

/-- The choice of test depends on the proposed colouring and flexible set.
It is made before any edges are sampled. -/
def firstTest (d : ℕ) (ℓ : ℝ) (c : V → α) (blank : α) :=
  ∀ x, 300000*ℓ ≤ ∑ i ∈ required c blank x, exp (-mass d c univ i-1)

theorem secondTest {d : ℕ} {r ℓ K f : ℝ} (hd : 2 ≤ d) (h : Scale d r ℓ K f)
    (c : V → α) (blank : α) (F : Finset V) (he : eligible d r f c blank F)
    (hne : ¬ firstTest d ℓ c blank) (x : V) :
    4 * threshold K f ℓ ≤ ∑ i ∈ required c blank x,
      mass d c F i * exp (-mass d c univ i-1) := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  rcases dichotomy (univ.erase blank) (mass d c univ) (mass d c F)
    (fun i _ => mass_nonneg d c F i) (fun i _ => mass_le d c F i)
    h.hr h.hK he.1 he.2 with h₁ | h₂
  · exfalso
    exact hne fun y =>
      (heavy_scale h.hl h.hK h.hr h.hr' h.hf hd' h.hbig h.hscale).trans (h₁ (c y))
  · exact (light_scale h.hf h.hscale h.hroom).trans (h₂ (c x))

def witness (d : ℕ) (r ℓ K f : ℝ) (blank : α)
    (c : V → α) (F Y : Finset V) (G : Network V) : Prop :=
  eligible d r f c blank F ∧ (Fintype.card V:ℝ)/10000 ≤ Y.card ∧
    if firstTest d ℓ c blank then ∀ x ∈ Y, (missing G c blank x:ℝ) ≤ ℓ
    else ∀ x ∈ Y, (released G c F (required c blank) x:ℝ) ≤ threshold K f ℓ

private theorem smaller {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P Q : Sample V → Prop} (h : ∀ s, P s → Q s) :
    ExposeT50.prob p P ≤ ExposeT50.prob p Q := by
  unfold ExposeT50.prob
  refine BitsT50.mono hp hp' ?_ _ _
  intro s
  by_cases hs : P s
  · simp [Rare44.ind,hs,h s hs]
  · unfold Rare44.ind
    simp only [hs, ↓reduceIte]
    split <;> norm_num

theorem witness_tail {d : ℕ} {r ℓ K f : ℝ} (hd : 2 ≤ d)
    (hn : (d:ℝ)^3 ≤ Fintype.card V) (h : Scale d r ℓ K f)
    (blank : α) (c : V → α) (F Y : Finset V) :
    ExposeT50.prob ((d:ℝ)/Fintype.card V)
      (fun s => witness d r ℓ K f blank c F Y (graph s)) ≤
        exp (-6*Fintype.card V*ℓ) := by
  obtain ⟨hp,hp'⟩ := edge_prob (by exact_mod_cast hd : 2 ≤ (d:ℝ)) hn
  have hl := h.hr.trans h.hr'
  by_cases all : ∃ s : Sample V, witness d r ℓ K f blank c F Y (graph s)
  · obtain ⟨s,he,hy,_⟩ := all
    by_cases hw : firstTest d ℓ c blank
    · refine le_trans (smaller hp hp' ?_)
        ((miss_tail d hd hn c blank Y (L:=ℓ) (fun x _ => hw x)).trans
          (exp_le_exp.mpr (heavy_exponent (Nat.cast_nonneg _) hl hy)))
      intro t ht
      simpa only [hw, ↓reduceIte] using ht.2.2
    · refine le_trans (smaller hp hp' ?_)
        ((sole_tail d hd hn c blank F Y (L:=threshold K f ℓ)
          (fun x _ => secondTest hd h c blank F he hw x)).trans
          (exp_le_exp.mpr (light_exponent (Nat.cast_nonneg _) hl hy h.hprice)))
      intro t ht
      simpa only [hw, ↓reduceIte] using ht.2.2
  · push Not at all
    simp only [ExposeT50.prob, Rare44.ind, all, ↓reduceIte, BitsT50.const]
    exact (exp_pos _).le

end PaperB.Tables92
#print axioms PaperB.Tables92.secondTest
#print axioms PaperB.Tables92.witness_tail
