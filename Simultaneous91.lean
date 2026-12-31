module
public import Common91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real EnsembleY50 Finset PaperB.Draw84
variable {V : Type*} [Fintype V]

def eligible (d : ℕ) (ℓ : ℝ) (q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (ℓ-2*log ℓ+log 2)| ≤ 1/10 ∧ rate d q ≤ -1/(q:ℝ)

/-- Part (a) holds on one event simultaneously for all eligible q.
The spectral error is paid only once. -/
theorem count_a_simultaneous {d : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 600*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    uniform d (fun G : Network V =>
      ∃ q, eligible d (log d) q ∧ ¬countA d q (log d) C₀ B G) ≤
      10*(d:ℝ)^3/Fintype.card V := by
  obtain ⟨M,hM⟩ := hh
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hv : (0:ℝ) < Fintype.card V := lt_of_lt_of_le
    (mul_pos (pow_pos (by linarith : (0:ℝ)<d) _) hp) hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  have band (q : ℕ) (h : eligible d (log d) q) : BandData V d M (q-1) (log d) C₀ B := by
    obtain ⟨hq,hb,hs⟩ := h
    have hq' : (↑(q-1:ℕ):ℝ)+1 = q := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ q)
    refine ⟨by omega,hn,exp_log (by linarith),hp,by linarith,hl,hc,?_,?_⟩
    · rw [hq']; exact hb
    · rw [hq',Nat.sub_add_cancel (by omega : 1 ≤ q)]; exact hs
  by_cases hx : ∃ q, eligible d (log d) q
  · obtain ⟨q₀,h₀⟩ := hx
    let E := (Icc 1 d).filter (eligible d (log d))
    let bad := fun q (G : Network V) => Centred45.residual G d ∧ ¬countA d q (log d) C₀ B G
    have hw (G : Network V) (h : ∃ q, eligible d (log d) q ∧ ¬countA d q (log d) C₀ B G) :
        ¬Centred45.residual G d ∨ ∃ q ∈ E, bad q G := by
      obtain ⟨q,hq,h⟩ := h
      by_cases hg : Centred45.residual G d
      · have h1 := hq.1
        have h2 : q-1+1 ≤ d := by exact_mod_cast (band q hq).ratios.2.1
        exact Or.inr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hq⟩,hg,h⟩
      · exact Or.inl hg
    apply (UnionH50.two d hw).trans
    have he (q : ℕ) (hq : q ∈ E) : uniform d (bad q) ≤ 2*(d:ℝ)^2/Fintype.card V := by
      have h := (mem_filter.mp hq).2
      have h1 := h.1
      have hu := (band q h).regular_failure
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hu
      exact hu
    have hc' : E.card ≤ d := by
      exact (card_filter_le _ _).trans (by rw [Nat.card_Icc];omega)
    have hu := (UnionH50.union d E bad (fun _ h => h)).trans (sum_le_sum he)
    rw [sum_const,nsmul_eq_mul] at hu
    have hu' := hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (by positivity))
    apply (add_le_add (band q₀ h₀).spectrum hu').trans
    exact le_of_eq (by ring)
  · have hn' : ∀ q, ¬eligible d (log d) q := not_exists.mp hx
    simp only [uniform,hn',false_and,exists_false,filter_false,card_empty,
      Nat.cast_zero,zero_div]
    positivity

end PaperB.Penalty87
#print axioms PaperB.Penalty87.count_a_simultaneous
