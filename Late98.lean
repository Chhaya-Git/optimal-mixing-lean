module
public import Poor98
public import Place98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable [Fintype V] [Nonempty V] {p h : ℕ} {θ : ℝ}

/-- A uniform bound on poor vertices is the remaining graph input in
the batch range. The exterior stays fixed during the entire iteration. -/
theorem batch_stage98 (hr : ∀ x, (G.nb x).card = d)
    (hc : Centred45.residual G d) (ht : SparseM50.small 4 (1/(d:ℝ)^3) G)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : (d:ℝ)^6 ≤ Fintype.card V)
    (hp : (d:ℝ)/(4*ℓ) ≤ (p:ℝ))
    (s : V → Option (Fin p)) (A : V → Finset (Option (Fin p))) (i : Fin p)
    (hs : Admissible G none A s) (hlive : ∀ x ∈ S, s x ≠ none)
    (ha : ∀ x ∈ S, A x = univ)
    (hh : (h:ℝ) ≤ ℓ) (hper : ∀ x ∈ S, (personal98 G none s S x).card ≤ h)
    (hf : ∀ t : V → Option (Fin p), PartialZ50.proper G S t →
      (∀ x ∈ S, t x ≠ none) → few98 G t (univ.erase none) h S θ ℓ)
    (T : Finset V) (hT : T ⊆ S) (hi : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ T)
    (hban : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ S → s y ≠ some i) :
    ∃ v, Reach G none A s v ∧ (∀ x ∈ T, v x = some i) ∧
      (∀ x ∈ S \ T, v x ≠ some i) ∧ (∀ x ∉ S, v x = s x) := by
  have hout (x : V) (hx : x ∈ S) : (((G.nb x \ S).image s).card:ℝ) ≤ 1+ℓ := by
    let L := (G.nb x \ S).image s
    have hsiz : L.card ≤ h+1 := by
      have he : (L.erase none).card ≤ h := hper x hx
      by_cases hm : none ∈ L
      · exact (card_erase_add_one hm).symm.le.trans (Nat.add_le_add_right he _)
      rw [erase_eq_of_notMem hm] at he
      omega
    refine (Nat.cast_le.mpr hsiz).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hh]
  refine clear_then_place98 hs (Option.some_ne_none i) hT hlive hi hban
    (fun x hx => by rw [ha x (hT hx)]; exact mem_univ _)
    (batch98 hr hc ht hd hl hn hp s A (some i) hs hlive ha hout ?_)
  intro t hreach hoff
  have hlive' : ∀ x ∈ S, t x ≠ none := fun x hx =>
    mt (hreach.blank_eq x).mp (hlive x hx)
  have hproper : PartialZ50.proper G S t := fun x hx y hy _ =>
    ((hreach.valid hs).proper x (hlive' x hx) y hy).symm
  refine early98_of (hf t hproper hlive') (notMem_erase _ _)
    (fun x hx => by rw [ha x hx]; exact subset_univ _) ?_ (some i)
  intro x hx
  have heq : (G.nb x \ S).image t = (G.nb x \ S).image s :=
    image_congr fun y hy => hoff y (mem_sdiff.mp hy).2
  rw [personal98,heq]
  exact hper x hx

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_stage98
