module
public import Joint115

@[expose] public section

/-! Empirical labels on directed ports are the product of the source
mass and the conditional letter frequency. Every port is counted once. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {V A : Type} [Fintype V] [Nonempty V] [Fintype A] {d : ℕ}
variable (f : V → A × (Fin d → A))

theorem ports_hist115 (a b : A) :
    (hist115 (ports115 f) (a,b):ℝ) = (Fintype.card V:ℝ) *
      ∑ z, emp115 f (a,z) * ∑ i, if z i = b then (1:ℝ) else 0 := by
  let g := fun y : A × (Fin d → A) =>
    if y.1 = a then ∑ i, if y.2 i = b then (1:ℝ) else 0 else 0
  have h : (hist115 (ports115 f) (a,b):ℝ) = ∑ v, g (f v) := by
    rw [hist115,←sum_boole,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    by_cases hx : (f v).1 = a <;> simp [ports115,g,hx]
  rw [h,empirical_avg115 f g,Fintype.sum_prod_type,sum_comm]
  refine congrArg (fun x : ℝ => Fintype.card V * x) (sum_congr rfl fun z _ => ?_)
  simp [g,mul_ite]

theorem ports_eq115 (a b : A) :
    emp115 (ports115 f) (a,b) = centre115 f a * freq (words115 f a) b := by
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  rw [emp115,ports_hist115,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_div_mul_left _ _ hn.ne',freq,←mul_div_assoc,mul_sum]
  refine congrArg (fun x : ℝ => x/d) (sum_congr rfl fun z _ => ?_)
  simp only [mul_sum,mul_ite,mul_one,mul_zero,joint_eq115]

theorem ports_law115 (hd : 0 < d) : Law (emp115 (ports115 f)) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact empirical_law115 _

theorem ports_sum115 (hd : 0 < d) (a : A) :
    ∑ b, emp115 (ports115 f) (a,b) = centre115 f a := by
  simp_rw [ports_eq115,←mul_sum]
  rcases ((centre_law115 f).nn a).eq_or_lt with h|h
  · rw [←h,zero_mul]
  rw [(freq_law (words_law115 f a h) hd).total,mul_one]

theorem ports_entropy115 (hd : 0 < d) :
    entropy (emp115 (ports115 f)) = entropy (centre115 f) +
      ∑ a, centre115 f a * entropy (freq (words115 f a)) :=
  entropy_chain115 _ _ _ (ports_eq115 f) (ports_sum115 f hd)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ports_hist115
#print axioms PaperB.Overlap107.ports_eq115
#print axioms PaperB.Overlap107.ports_law115
#print axioms PaperB.Overlap107.ports_sum115
#print axioms PaperB.Overlap107.ports_entropy115
