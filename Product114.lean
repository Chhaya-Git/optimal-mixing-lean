module
public import ProductFreq114
public import WordCount114

@[expose] public section

/-! The independent profile is feasible: each source has enough word
positions, each word law has total mass one, and exchange of the ends of
an edge leaves the product of the source and letter frequencies unchanged. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

theorem card_pair_pos114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) (a : Cell q) :
    0 < ((univ.filter (fun z : Fin d → Cell q => valid a z)).card:ℝ) := by
  rw [card_pair114 hq]
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := Draw84.p_pos (by omega) hd
  exact pow_pos (mul_pos (pow_pos hQ d) hp) 2

theorem product_law114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) (a : Cell q) :
    Law (productWord114 d a) := by
  constructor
  · intro z
    unfold productWord114
    split
    · positivity
    exact le_rfl
  unfold productWord114
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one_div,
    div_self (card_pair_pos114 hq hd a).ne']

theorem product_freq114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) (a b : Cell q) :
    freq (productWord114 d a) b = if compat a b then 1/((q:ℝ)-1)^2 else 0 :=
  product_freq_of_law114 hq (by omega) a (product_law114 hq hd a) b

theorem product_profile114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    Profile (flat114 q) (productWord114 d) where
  bal := balanced_flat114 hq
  len := by omega
  law a _ := product_law114 hq hd a
  support a _ := product_support114 a
  reversal a b := by
    have hc : compat a b ↔ compat b a := and_congr ne_comm ne_comm
    rw [product_freq114 hq hd,product_freq114 hq hd]
    by_cases h : compat b a <;> simp only [hc,h,cell,flat114,ite_true,ite_false]

theorem product_independent114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    Independent (flat114 q) (productWord114 d) :=
  ⟨fun _ _ => rfl,product_freq114 hq hd,fun _ _ => rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.product_law114
#print axioms PaperB.Overlap107.product_freq114
#print axioms PaperB.Overlap107.product_profile114
#print axioms PaperB.Overlap107.product_independent114
