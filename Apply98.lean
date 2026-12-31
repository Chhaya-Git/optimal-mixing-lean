module
public import Density98
public import Install98
public import Numbers98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable [Fintype V] [Nonempty V]

/-- The two target inequalities suffice in the presence of the residual
matrix bound and the thin-cut event. The fixed part of the neighbourhood
may use up to ℓ distinct colours in addition to the blank. -/
theorem apply98 {p : ℕ} {m : ℝ}
    (hr : ∀ x, (G.nb x).card = d) (hc : Centred45.residual G d)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (ht : thin98 d ℓ (c/64) G) (hbig : 4096 ≤ c*ℓ)
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hm : c*ℓ ≤ m)
    (hp : 0 < p) (hload : (d:ℝ)/p ≤ 2*ℓ)
    (s : V → Option (Fin p)) (A : V → Finset (Option (Fin p)))
    (Z : Finset V) (b : Option (Fin p))
    (hs : Admissible G none A s) (ha : ∀ x ∉ Z, A x = univ)
    (hsmall : ((marked G none A Z m s).card:ℝ) ≤ Fintype.card V/ℓ^16)
    (hb : (((marked G none A Z m s).filter fun x => s x = b).card:ℝ) ≤
      Fintype.card V/((d:ℝ)*ℓ^4))
    (hout : ∀ x ∈ active s none \ Z,
      (((G.nb x \ (active s none \ Z)).image s).card:ℝ) ≤ 1+ℓ) :
    ∃ v, Reach G none A s v ∧ (∀ x ∈ active s none \ Z, v x ≠ b) ∧
      (∀ x ∉ active s none \ Z, v x = s x) := by
  obtain ⟨k,h,cap,hk,hk',hg,hroom,hcap⟩ := numbers98 hd hl hp hload hc₀ hc₁ hbig
  have hd₀ : 0 < (d:ℝ) := hd.symm ▸ exp_pos _
  let S := active s none \ Z
  let E := marked G none A Z m s
  let D := S ∩ E
  have hDS : D ⊆ S := inter_subset_left
  have hD : D ⊆ E := inter_subset_right
  have hlive : ∀ x ∈ S, s x ≠ none := fun _ hx => mem_active.mp (mem_sdiff.mp hx).1
  have hsize (x : V) (hx : x ∈ S) (hn : x ∉ D) : k+2 ≤ size G none A s x := by
    have he : m ≤ (size G none A s x:ℝ) := le_of_not_gt (fun hlt =>
      hn (mem_inter.mpr ⟨hx,mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨(mem_sdiff.mp hx).1,hlt⟩))⟩))
    exact_mod_cast (hk'.trans hm).trans he
  have hi : users S s b ∩ D ⊆ E.filter (fun x => s x = b) := fun _ hx =>
    mem_filter.mpr ⟨hD (mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hpool := option_pool98 G b A s S D hDS (fun x hx => ha x (mem_sdiff.mp hx).2)
    (fun x hx => hout x (hDS hx)) hroom
  refine install98 G none b A s S D (h:=h) (k:=k) (cap:=cap) hc hd hl
    (Nat.cast_pos.mpr hp) hload hs hlive hDS
    ((Nat.cast_le.mpr (card_le_card hD)).trans hsmall) hsize
    (fun x _ => (hr x).le.trans (Nat.cast_le.mp hg)) hpool
    (density98 hr hd₀ ht hbig hk hs hlive b) ?_
  intro R hR
  have hcost := allowance98 hd₀ hl (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr (card_le_card hi)).trans hb) hR (Nat.cast_nonneg _) hcap
  simpa only [allowance, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow] using hcost

end PaperB.Clear97
#print axioms PaperB.Clear97.apply98
