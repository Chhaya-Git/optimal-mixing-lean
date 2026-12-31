module
public import ProductPhi114
public import First114

@[expose] public section

/-! The one-coordinate reference profile. The centre is uniform over
all names. Given the centre, each letter is uniform over the remaining
names by relabelling the words, including when d = q - 1. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

def oneFlat114 (q : ℕ) (_ : Fin q) := 1/(q:ℝ)

def oneWord114 (d : ℕ) (a : Fin q) (z : Fin d → Fin q) :=
  if validOne114 a z then
    1/((univ.filter (fun z : Fin d → Fin q => validOne114 a z)).card:ℝ) else 0

theorem one_flat_law114 (hq : 3 ≤ q) : Law (oneFlat114 q) := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ => by unfold oneFlat114; positivity,?_⟩
  simp only [oneFlat114,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_one_div,div_self hp.ne']

theorem one_word_law114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) (a : Fin q) :
    Law (oneWord114 d a) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := Draw84.p_pos (by omega) hd
  refine ⟨fun z => ?_,?_⟩
  · unfold oneWord114
    split
    · positivity
    exact le_rfl
  unfold oneWord114
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one_div,card_one114 hq,
    div_self (mul_pos (pow_pos hQ d) hp).ne']

theorem one_word_support114 (a : Fin q) (z : Fin d → Fin q)
    (hz : 0 < oneWord114 d a z) : validOne114 a z := by
  by_contra h
  simp [oneWord114,h] at hz

theorem one_word_symm114 (d : ℕ) {a b c : Fin q} (hb : b ≠ a) (hc : c ≠ a) :
    freq (oneWord114 d a) b = freq (oneWord114 d a) c := by
  let σ := Equiv.swap b c
  have hi : σ a = a := Equiv.swap_apply_of_ne_of_ne hb.symm hc.symm
  have hbc : σ b = c := Equiv.swap_apply_left _ _
  let e : Equiv.Perm (Fin d → Fin q) := Equiv.arrowCongr (Equiv.refl _) σ
  have hn (i : Fin q) : σ i ≠ a ↔ i ≠ a := by rw [←hi,σ.injective.ne_iff,hi]
  unfold freq
  refine congrArg (fun x : ℝ => x / d) (Fintype.sum_equiv e _ _ (fun z => ?_))
  have hv : validOne114 a (e z) ↔ validOne114 a z := by
    refine and_congr (forall_congr' fun i => hn (z i)) ?_
    constructor
    · intro h k hk
      obtain ⟨i,he⟩ := h (σ k) ((hn k).mpr hk)
      exact ⟨i,σ.injective he⟩
    intro h k hk
    obtain ⟨i,he⟩ := h (σ.symm k) (fun he => hk
      ((σ.apply_symm_apply k).symm.trans ((congrArg σ he).trans hi)))
    exact ⟨i,(congrArg σ he).trans (σ.apply_symm_apply k)⟩
  refine sum_congr rfl fun i _ => ?_
  have he : e z i = c ↔ z i = b := by rw [←hbc]; exact σ.injective.eq_iff
  by_cases h : z i = b <;> by_cases h' : validOne114 a z <;>
    simp only [oneWord114,hv,he,h,h',ite_true,ite_false]

theorem one_word_freq114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) (a b : Fin q) :
    freq (oneWord114 d a) b = if b ≠ a then 1/((q:ℝ)-1) else 0 := by
  have hf := freq_law (one_word_law114 hq hd a) (by omega)
  have hz : freq (oneWord114 d a) a = 0 := by
    refine (hf.nn a).eq_or_lt.elim Eq.symm (fun h => ?_)
    obtain ⟨z,hz,i,hi⟩ := freq_witness h
    exact ((one_word_support114 a z hz).1 i hi).elim
  by_cases hb : b = a
  · simp [hb,hz]
  rw [ite_eq_left hb,eq_div_iff (show 0 < (q:ℝ)-1 by
    linarith only [size (balanced_flat114 hq)]).ne',mul_comm]
  have he : ∑ c ∈ univ.erase a, freq (oneWord114 d a) c = 1 := by
    rw [sum_erase_eq_sub (mem_univ _),hf.total,hz,sub_zero]
  have hc (c : Fin q) (h : c ∈ univ.erase a) := one_word_symm114 d (mem_erase.mp h).1 hb
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one] at he
  exact he

theorem one_profile114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    OneProfile114 (oneFlat114 q) (oneWord114 d) where
  large := hq
  draws := hd
  centre := one_flat_law114 hq
  law a _ := one_word_law114 hq hd a
  support a _ := one_word_support114 a
  reversal a b := by
    rw [one_word_freq114 hq hd,one_word_freq114 hq hd]
    by_cases h : b = a
    · rw [h]
    simp only [oneFlat114,ite_eq_left h,ite_eq_left (Ne.symm h)]

theorem one_product_phi114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    onePhi114 (oneFlat114 q) (oneWord114 d) = Draw84.rate d q := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := Draw84.p_pos (by omega) hd
  have hx := one_flat_law114 hq
  have he := hx.uniform_entropy114 (M:=(q:ℝ)) (fun _ _ => rfl)
  have hf (a : Fin q) : entropy (freq (oneWord114 d a)) = log ((q:ℝ)-1) := by
    apply (freq_law (one_word_law114 hq hd a) (by omega)).uniform_entropy114
    intro b hb
    rw [one_word_freq114 hq hd] at hb ⊢
    by_cases h : b ≠ a
    · exact ite_eq_left h
    rw [ite_eq_right h] at hb
    exact (lt_irrefl _ hb).elim
  have hw (a : Fin q) : entropy (oneWord114 d a) =
      log (((q:ℝ)-1)^d * Draw84.p d (q-1)) := by
    rw [←card_one114 hq a d]
    apply (one_word_law114 hq hd a).uniform_entropy114
    intro z hz
    exact ite_eq_left (one_word_support114 a z hz)
  have hdiv : 1 - 1/(q:ℝ) = ((q:ℝ)-1)/q := by field_simp
  simp only [onePhi114,he,hw,hf,←sum_mul,hx.total,one_mul]
  rw [Draw84.rate,hdiv,log_div hQ.ne' hq'.ne',log_mul (pow_pos hQ d).ne' hp.ne',log_pow]
  ring

theorem one_feasible114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    OneProfile114 (oneFlat114 q) (oneWord114 d) ∧
      onePhi114 (oneFlat114 q) (oneWord114 d) = Draw84.rate d q :=
  ⟨one_profile114 hq hd,one_product_phi114 hq hd⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_flat_law114
#print axioms PaperB.Overlap107.one_word_law114
#print axioms PaperB.Overlap107.one_word_symm114
#print axioms PaperB.Overlap107.one_word_freq114
#print axioms PaperB.Overlap107.one_profile114
#print axioms PaperB.Overlap107.one_product_phi114
#print axioms PaperB.Overlap107.one_feasible114
