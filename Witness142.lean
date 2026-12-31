module
public import Common139

@[expose] public section

/-! The centered indicator of a single vertex colour yields the
universal upper bound 1/n on the discrete heat-bath spectral gap. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

theorem site_estimate142 (hn : 0 < Fintype.card V) (v : V)
    (f : G.State (Fin q) → ℝ)
    (hf : ∀ s t : G.State (Fin q), s.val v = t.val v → f s = f t) :
    (1-1/(Fintype.card V:ℝ))*mass G.uniform f ≤ pair G.uniform (G.heat f) f := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let X := G.siteLaw (Fin q) 0
  have he (x : V) (hx : x ≠ v) : (X x).avg G.uniform f = f := by
    exact funext ((X x).fixed G.uniform G.uniform_pos f fun s t h => hf s t (G.agree h hx.symm))
  have h := Walk.Accuracy.mixed G.uniform_pos (G.siteLaw (Fin q) 0) f f
  rw [G.step_eq] at h
  simp only [pair_self] at h
  have hs : ∑ x ∈ univ.erase v, mass G.uniform ((X x).avg G.uniform f) =
      ((Fintype.card V:ℝ)-1)*mass G.uniform f := by
    rw [sum_congr rfl (fun x hx => congrArg (mass G.uniform) (he x (mem_erase.mp hx).1)),
      sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ Fintype.card V from hn),Nat.cast_one]
  have hsum : ((Fintype.card V:ℝ)-1)*mass G.uniform f ≤
      (Fintype.card V:ℝ) * pair G.uniform (G.heat f) f := by
    rw [h,←hs]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset v univ)
      (fun _ _ _ => Chain.mass_nn G.uniform G.uniform_pos _)
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
  exact hsum

theorem witness142 (hn : 0 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) :
    ∃ f : G.State (Fin q) → ℝ, tot G.uniform f = 0 ∧ 0 < mass G.uniform f ∧
      (1-1/(Fintype.card V:ℝ))*mass G.uniform f ≤ pair G.uniform (G.heat f) f := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
  let s := Classical.choice he
  obtain ⟨b,hb⟩ : ∃ b : Fin q, b ≠ s.val v := by
    let a₀ : Fin q := ⟨0,by omega⟩
    let a₁ : Fin q := ⟨1,by omega⟩
    by_cases h : a₀ = s.val v
    · exact ⟨a₁,h ▸ (show a₁ ≠ a₀ from fun e => (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val e))⟩
    exact ⟨a₀,h⟩
  let σ := Equiv.swap (s.val v) b
  let t : G.State (Fin q) := ⟨σ ∘ s.val,fun i j h => σ.injective.ne (s.property i j h)⟩
  let g (u : G.State (Fin q)) : ℝ := if u.val v = s.val v then 1 else 0
  let f (u : G.State (Fin q)) := g u - tot G.uniform g
  refine ⟨f,?_,?_,site_estimate142 hn v f ?_⟩
  · have hu := G.uniform_sum (C := Fin q)
    simp only [f,tot,mul_sub,sum_sub_distrib,←sum_mul,hu,one_mul,sub_self]
  · have hv : t.val v = b := Equiv.swap_apply_left _ _
    have hne : ∃ u, f u ≠ 0 := by
      by_contra! hz
      have hst := (hz s).trans (hz t).symm
      simp [f,g,hv,hb] at hst
    obtain ⟨u,hu⟩ := hne
    exact sum_pos' (fun _ _ => mul_nonneg (G.uniform_pos _).le (sq_nonneg _))
      ⟨u,mem_univ u,mul_pos (G.uniform_pos _) (sq_pos_of_ne_zero hu)⟩
  intro i j hij
  simp only [f,g,hij]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.site_estimate142
#print axioms PaperB.Overlap107.witness142
