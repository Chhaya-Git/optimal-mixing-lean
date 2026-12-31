module
public import Witness99
public import OneSite44

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset
set_option maxHeartbeats 1200000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {U : Finset V} {d h : ℕ}

/-- The short-list test concerns only the initial prescriptions and the
successive bans of i. In particular W itself need not be closed. -/
def shortBans99 (G : Network V) (U : Finset V) (s : G.State C) (x : V) (i : C) :=
  let W := insert x Uᶜ
  ∀ t : G.State C, G.pin U s = G.pin U t → t.val x = i →
    ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S →
      4 * (G.shortList y (G.banned W x t S)).card ≤ (G.banned W x t S).card

/-- The statement in counts. Starting with a witness lets us use the
sequential restriction and recolouring bounds on the prescribed fibre. -/
theorem marginal_count99 (hg : ready99 d G)
    (hq : Penalty87.eligible d (Real.log d) (Fintype.card C))
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h Uᶜ)
    (hk : h+4 ≤ RangeF50.threshold (Real.log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y)
    (hs : shortBans99 G U s x i) :
    (G.fixed Uᶜ s).card ≤ 2^d * (Fintype.card C *
      ((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card) := by
  obtain ⟨t,he,ht⟩ := witness99 hg hq hc hk hw s x hx i hi
  let W := insert x Uᶜ
  have hw' : W.erase x = Uᶜ := erase_insert (notMem_compl.mpr hx)
  have same : G.fixed Uᶜ t = G.fixed Uᶜ s := by
    ext a
    simp only [Network.fixed,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ha y hy => (ha y hy).trans (G.pin_eq.mp he y (mem_compl.mp hy)).symm
    exact fun ha y hy => (ha y hy).trans (G.pin_eq.mp he y (mem_compl.mp hy))
  have start : G.banned W x t ∅ = G.fixed Uᶜ s := by
    rw [← same]
    ext a
    simp [Network.banned,Network.fixed,hw']
  have finish : G.fixed W t = (G.fixed Uᶜ s).filter (fun a => a.val x = i) := by
    rw [← same]
    ext a
    simp only [W,Network.fixed,mem_filter,mem_univ,true_and,forall_mem_insert,ht,and_comm]
  have free (y : V) (hy : y ∈ G.nb x \ W) : y ∉ W.erase x :=
    fun hy' => (mem_sdiff.mp hy).2 (mem_of_mem_erase hy')
  have h₁ := G.iterate t (G.nb x \ W) free (hs t he ht)
  have h₂ := G.recolour W x t
  have bound : (G.nb x \ W).card ≤ d :=
    (card_le_card sdiff_subset).trans (hg.2.2.2.1 x).le
  rw [start] at h₁
  rw [finish] at h₂
  exact h₁.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) bound) h₂)

/-- Proposition (b), conditional on the short-list tests. The denominator
is positive because the prescribed state s is itself a member. -/
theorem marginal99 (hg : ready99 d G)
    (hq : Penalty87.eligible d (Real.log d) (Fintype.card C))
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h Uᶜ)
    (hk : h+4 ≤ RangeF50.threshold (Real.log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y)
    (hs : shortBans99 G U s x i) :
    0 < ((G.fixed Uᶜ s).card:ℝ) ∧ (1/2:ℝ)^d / Fintype.card C ≤
      (((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card:ℝ) / (G.fixed Uᶜ s).card := by
  have h₀ : 0 < ((G.fixed Uᶜ s).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨s,by simp [Network.fixed]⟩)
  have h₁ : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le hq.1)
  refine ⟨h₀,?_⟩
  have bound : ((G.fixed Uᶜ s).card:ℝ) ≤ (2:ℝ)^d * ((Fintype.card C:ℝ) *
      ((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card) :=
    by exact_mod_cast marginal_count99 hg hq hc hk hw s x hx i hi hs
  rw [div_pow,one_pow,div_div,div_le_div_iff₀ (by positivity) h₀]
  linarith only [bound]

end PaperB.Clear97
#print axioms PaperB.Clear97.shortBans99
#print axioms PaperB.Clear97.marginal_count99
#print axioms PaperB.Clear97.marginal99
