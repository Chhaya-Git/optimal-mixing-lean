module
public import Site151

@[expose] public section

/-! A single-site colour test gives a lower bound on the time required for
uniform total variation accuracy from all starting colourings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant

variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ} {η : ℝ}

theorem site_error151 (hn : 1 < Fintype.card V) (he : Nonempty (G.State (Fin q)))
    (h : ∀ (x : G.State (Fin q)) (A : Finset (G.State (Fin q))),
      |G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t| ≤ η) (v : V) :
    (∑ x : G.State (Fin q), G.uniform x * G.heat^[k]
      (fun y => (if y.val v = x.val v then (1:ℝ) else 0) - 1/(q:ℝ)) x) ≤ η := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hstep := Walk.step_one G.uniform_pos (G.siteLaw (Fin q) 0)
  rw [G.step_eq] at hstep
  have hone := Function.iterate_fixed hstep k
  calc
    _ ≤ ∑ x : G.State (Fin q), G.uniform x * η := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (G.uniform_pos x).le
      let A := univ.filter (fun t : G.State (Fin q) => t.val v = x.val v)
      have hA : (∑ t ∈ A, G.uniform t) = 1/(q:ℝ) := by
        simpa only [tot,mul_ite,mul_one,mul_zero,←sum_filter] using marginal143 he v (x.val v)
      have hlin := heat_sub142 k (flag139 A) (fun _ => 1) (1/(q:ℝ))
      rw [hone] at hlin
      simp only [mul_one] at hlin
      have hy := (abs_le.mp (h x A)).2
      rw [hA] at hy
      have hz := congrFun hlin x
      simp only [A,flag139,mem_filter,mem_univ,true_and] at hz hy
      exact hz.le.trans hy
    _ = η := by rw [←sum_mul,G.uniform_sum,one_mul]

theorem error_sharp151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q)))
    (h : ∀ (x : G.State (Fin q)) (A : Finset (G.State (Fin q))),
      |G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t| ≤ η) :
    ((Fintype.card V:ℝ)-1)*Real.log (1/((q:ℝ)/(q-1)*η)) ≤ k := by
  obtain ⟨v⟩ := (Fintype.card_pos_iff (α:=V)).mp (by omega)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hpos : 0 < (q:ℝ)-1 := sub_pos.mpr hq'
  have hgap : 0 < 1-1/(q:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hq'))
  apply logarithm142 (by exact_mod_cast hn)
  rw [show (q:ℝ)/(q-1)*η = η / (1-1/(q:ℝ)) by
    rw [show 1-1/(q:ℝ) = ((q:ℝ)-1)/q by field_simp,div_div_eq_mul_div]
    ring,le_div_iff₀ hgap]
  exact (site_sharp151 hn hq he v k).trans (site_error151 hn he h v)

theorem error151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q) (he : Nonempty (G.State (Fin q)))
    (h : ∀ (x : G.State (Fin q)) (A : Finset (G.State (Fin q))),
      |G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t| ≤ η) :
    ((Fintype.card V:ℝ)-1)*Real.log (1/(2*η)) ≤ k := by
  obtain ⟨v⟩ := (Fintype.card_pos_iff (α:=V)).mp (by omega)
  apply logarithm142 (by exact_mod_cast hn)
  linarith only [(site151 hn hq he v k).trans (site_error151 hn he h v)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.site_error151
#print axioms PaperB.Overlap107.error_sharp151
#print axioms PaperB.Overlap107.error151
