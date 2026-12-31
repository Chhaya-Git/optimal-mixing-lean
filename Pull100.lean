module
public import Bans100
public import Start100

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Independent44
set_option maxHeartbeats 400000

/-- Adding an independent copy of the labels on the isolated sites
does not increase the relative mass of any subevent. -/
private theorem pull_rate100 {Ω Ξ Γ : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Γ]
    (e : Ω ≃ Ξ × Γ) {p : Ω → Prop} {r : Ξ → Prop}
    (h : ∀ a, p a → r (e a).1) {b : ℝ}
    (hr : mass r ≤ b * Fintype.card Ξ) : mass p ≤ b * Fintype.card Ω := by
  have he : mass (fun a => r (e a).1) = mass r * Fintype.card Γ := by
    rw [mass,mass,e.sum_comp (fun u => ind (r u.1)),Fintype.sum_prod_type]
    simp [mul_sum,mul_comm]
  refine (mass_mono h).trans ?_
  rw [he,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

private theorem pull_ordinary100 {V C Ξ Γ : Type*}
    [Fintype V] [Fintype C] [Fintype Ξ] [Fintype Γ]
    (G : Network V) (L : V → Finset C) (m : ℕ)
    (e : LState G L ≃ Ξ × Γ) (r : Ξ → Prop)
    (hr : mass r ≤ 1/1024 * Fintype.card Ξ)
    (h : ∀ a, ¬GridD50.start m a → r (e a).1) :
    ApplyD50.ordinary G L m := by
  unfold ApplyD50.ordinary
  exact pull_rate100 e h hr

private theorem size_dec100 {V C : Type*} [Fintype C] (e e' : DecidableEq C)
    (G : Network V) (blank : C) (A : V → Finset C) (s : V → C) (x : V) :
    @size V C _ e G blank A s x = @size V C _ e' G blank A s x := by
  rw [Subsingleton.elim e e']

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Isolated prescribed vertices have the full list in the cut graph.
At unpinned vertices the masked and cut lists have the same length. -/
theorem pull100 (G : Network V) (W : Finset V) (x : V) (i : G.State (Fin q))
    (Y : Finset V) (hY : Y ⊆ G.nb x \ W) (m : ℕ) (hm : m ≤ q)
    (hb : mass (fun s : Whole100 G (masks100 W x i.val Y) =>
        bad100 G (masks100 W x i.val Y) m s.val) ≤
      1/1024 * Fintype.card (Whole100 G (masks100 W x i.val Y))) :
    ApplyD50.ordinary (Free45.cut G (W.erase x)) (Free45.lists G W x i Y) m := by
  let e := (Free45.split G W x i Y hY).trans
    (Equiv.prodCongr (bans100 G W x i Y hY) (Equiv.refl _))
  refine pull_ordinary100 (Free45.cut G (W.erase x)) (Free45.lists G W x i Y) m e
    (fun s => bad100 G (masks100 W x i.val Y) m s.val) hb ?_
  intro s hs
  refine (lt_of_not_ge hs).trans_le (mass_mono ?_)
  intro v hv
  change (act (Free45.lists G W x i Y) s v).card < m at hv
  by_cases h : v ∈ W.erase x
  · have hfull : act (Free45.lists G W x i Y) s v = univ := by
      have hcut : (Free45.cut G (W.erase x)).nb v = ∅ := ite_eq_left h
      have hpin : Free45.lists G W x i Y v = univ := ite_eq_left h
      simp only [act,hcut,hpin,notMem_empty,false_implies,implies_true,filter_true]
    rw [hfull,card_univ,Fintype.card_fin] at hv
    exact (not_lt_of_ge hm hv).elim
  rw [list100 G W x i Y hY s v h] at hv
  exact lt_of_eq_of_lt (size_dec100 _ _ _ _ _ _ _) hv

end PaperB.Redraw93
#print axioms PaperB.Redraw93.pull100
