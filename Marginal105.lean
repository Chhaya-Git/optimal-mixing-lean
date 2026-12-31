module
public import Frame105
public import GrowLocalPin99v103
public import CountMarginal104

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB Independent44 Free45 Flags.Secant.Adaptive PaperB.Clear97
namespace High105
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {ℓ b : ℝ} {W U : Finset V} {x : V} {d h : ℕ}

theorem cut_frame (F : Frame G (fun _ => (univ : Finset C)) ℓ b)
    (hc : sparseClosed G.nb h (W.erase x)) (hh : (h : ℝ) ≤ ℓ ^ 2)
    (i : G.State C) (S : Finset V) :
    Frame (Free45.cut G (W.erase x)) (Free45.lists G W x i S) ℓ b :=
  subgraph F (fun _ _ hy => ((Free45.mem_cut G).mp hy).2.2)
    (fun y => (Nat.cast_le.mpr (WideInherit99.list_bound hc i S y)).trans hh)

theorem pinned (F : Frame G (fun _ => (univ : Finset C)) ℓ b)
    (hc : sparseClosed G.nb h (W.erase x)) (hh : (h : ℝ) ≤ ℓ ^ 2)
    (i : G.State C) (S : Finset V) (hS : S ⊆ G.nb x \ W) (y : V) (hy : y ∉ W)
    (hshort : 4 * Rare44.mass (fun s : LState (cut G (W.erase x)) (lists G W x i S) =>
      Frame45.short (lists G W x i S) b s y) ≤
      Fintype.card (LState (cut G (W.erase x)) (lists G W x i S))) :
    4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
  have H := cut_frame F hc hh i S
  let _ : Nonempty C := Fintype.card_pos_iff.mp H.hq
  have h₁ := WidePins99.pullback (Free45.split G W x i S hS) (fun t => (G.legal y t.1).card < 4)
    _ (fun s hs => by
      have hsub := (card_le_card (Free45.sub G W x i S hS y hy s)).trans hs.le
      have hr : ((act (lists G W x i S) s y).card : ℝ) ≤ 4 := by exact_mod_cast hsub
      unfold Frame45.short
      linarith only [hr,H.min,H.scale]) hshort
  rw [Fintype.card_coe] at h₁
  have h' : (4:ℝ) * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
    rw [Network.shortList, Network.card_filter_mass]
    exact h₁
  exact_mod_cast h'

theorem marginal (hg : ready99 d G)
    (hq : RangeF50.Range (Fintype.card V) d (Fintype.card C) (Real.log d))
    (ha : ActiveZ50.Active G C (Real.log d))
    (hc : sparseClosed G.nb h Uᶜ)
    (hk : h+4 ≤ RangeF50.threshold (Real.log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y)
    (hs : ∀ (W : Finset V) (x : V), sparseClosed G.nb h (W.erase x) →
      ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10) →
      ∀ (t : G.State C) (S : Finset V), S ⊆ G.nb x \ W → ∀ y ∉ W,
      4 * (G.shortList y (G.banned W x t S)).card ≤ (G.banned W x t S).card) :
    0 < ((G.fixed Uᶜ s).card:ℝ) ∧ (1/2:ℝ)^d / Fintype.card C ≤
      (((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card:ℝ) / (G.fixed Uᶜ s).card := by
  refine marginal104 hg hq ha hc hk hw s x hx i hi ?_
  intro t _ _ S hS y hy _
  have he : (insert x Uᶜ).erase x = Uᶜ := erase_insert (notMem_compl.mpr hx)
  exact hs (insert x Uᶜ) x (he.symm ▸ hc) (by rw [he]; exact hw) t S hS y (mem_sdiff.mp hy).2

end High105
#print axioms High105.cut_frame
#print axioms High105.pinned
#print axioms High105.marginal
