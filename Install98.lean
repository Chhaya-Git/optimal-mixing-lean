module
public import Pool97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset Real Redraw93

variable {V C : Type*}

/-- The original palette has p active colours and a separate blank marker.
Removing b and all colours currently used by exterior neighbours leaves
a pool whose original blockers all lie in S. -/
theorem option_pool98 (G : Network V) {p : ℕ} (b : Option (Fin p))
    (A : V → Finset (Option (Fin p))) (s : V → Option (Fin p)) (S D : Finset V)
    {k h : ℕ} {ℓ : ℝ} (hDS : D ⊆ S) (ha : ∀ x ∈ S, A x = univ)
    (hout : ∀ x ∈ D, (((G.nb x \ S).image s).card : ℝ) ≤ 1+ℓ)
    (hroom : (k:ℝ)+h+(p:ℝ)/2+2+ℓ ≤ p) :
    ∀ x ∈ D, ∃ M : Finset (Option (Fin p)),
      ((k:ℝ)+h)+(p:ℝ)/2 ≤ M.card ∧ M ⊆ A x ∧ none ∉ M ∧ b ∉ M ∧
      blockers G s x M ⊆ S := by
  intro x hx
  let L := (univ : Finset (Fin p)).image some
  let E := (G.nb x \ S).image s
  let M := L \ insert b E
  have hL : L.card = p := by
    rw [show L = (univ : Finset (Fin p)).image some from rfl,
      card_image_of_injective _ (Option.some_injective (Fin p)), card_univ, Fintype.card_fin]
  have hm : p ≤ M.card + (E.card + 1) := by
    have hc : L.card - (insert b E).card ≤ M.card := le_card_sdiff _ _
    have hi := card_insert_le b E
    omega
  have hm' : (p:ℝ) ≤ M.card + ((E.card:ℝ) + 1) := by exact_mod_cast hm
  have he : (E.card : ℝ) ≤ 1 + ℓ := hout x hx
  refine ⟨M,by linarith only [hroom,hm',he],?_,?_,?_,?_⟩
  · rw [ha x (hDS hx)]
    exact subset_univ _
  · intro hi
    have hn : none ∈ L := (mem_sdiff.mp hi).1
    simp [L] at hn
  · intro hi
    exact (mem_sdiff.mp hi).2 (mem_insert_self _ _)
  · intro y hy
    obtain ⟨hxy,hmy⟩ := mem_filter.mp hy
    by_contra hn
    exact (mem_sdiff.mp hmy).2
      (mem_insert_of_mem (mem_image_of_mem s (mem_sdiff.mpr ⟨hxy,hn⟩)))

variable [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]

/-- Combine the spectral deletion order, the available colour pools,
and the density bound on the closure to clear b without touching V ∖ S. -/
theorem install98 (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S D : Finset V) {h k cap : ℕ} {d p ℓ : ℝ}
    (hc : Centred45.residual G d) (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hp : 0 < p) (hload : d/p ≤ 2*ℓ)
    (hs : Admissible G blank A s) (hlive : ∀ x ∈ S, s x ≠ blank)
    (hDS : D ⊆ S) (hD : (D.card:ℝ) ≤ Fintype.card V/ℓ^16)
    (hsize : ∀ x ∈ S, x ∉ D → k+2 ≤ size G blank A s x)
    (hdeg : ∀ x ∈ D, (G.nb x).card ≤ h*cap)
    (hpool : ∀ x ∈ D, ∃ M : Finset C,
      ((k:ℝ)+h)+p/2 ≤ M.card ∧ M ⊆ A x ∧ blank ∉ M ∧ b ∉ M ∧
      blockers G s x M ⊆ S)
    (hdens : ∀ U ⊆ S, U.Nonempty →
      ((U \ users S s b).card:ℝ) ≤ Fintype.card V/d →
      ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card)
    (hallow : ∀ R : Finset V, (R.card:ℝ) ≤ 6400*Fintype.card V/(d*ℓ^14) →
      (allowance (users S s b) D R (k*cap):ℝ) ≤ Fintype.card V/d) :
    ∃ v, Reach G blank A s v ∧ (∀ x ∈ S, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) := by
  obtain ⟨hR, hpeel⟩ := peel97_auto hc hd hp hl D hD hload
  have hfree (x : V) (hx : x ∈ S) (hn : x ∉ D) :=
    supply_free hs (hlive x hx) (hsize x hx hn) b
  obtain ⟨L,r,hchoices⟩ := assemble hlive hDS hfree (supply_of_pool hdeg hpool) hpeel
  apply hchoices.clear hs
  intro U hU hne hu
  exact hdens U hU hne ((Nat.cast_le.mpr hu).trans (hallow _ hR))

end PaperB.Clear97

#print axioms PaperB.Clear97.option_pool98
#print axioms PaperB.Clear97.install98
