module
public import JSCoreDeals

@[expose] public section

/-! Reduction of saving150 to a fixed-colouring estimate on deals where class sizes and pools
are regular. The estimate has no simplicity-conditioning or histogram costs left to pay. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset SlotsBF50 GraphBM50 EnsembleY50 Filter
set_option maxHeartbeats 2300000

variable {q n m d : ℕ} {c : ℝ}

def fraction (d q : ℕ) : ℝ := (1 - q * log (d:ℝ)/(d:ℝ))/5

def simpleBad (f : Fin n → Fin q) (e : Deals (Fin n) d m) : Prop :=
  EdgeBL50.Simple (source e) univ ∧ bad150 q n (network (source e)) f

def residual (c : ℝ) (d q : ℕ) : Prop :=
  ∀ᶠ n in evenSizes115 d, ∀ m, n*d = 2*m →
    ∀ f : Fin n → Fin q, balanced (fraction d q) (classes f) →
    prob (fun e : Deals (Fin n) d m => simpleBad f e ∧ routine (fraction d q) f e) ≤
    prob (d:=d) (m:=m) (succeeds (· ≠ ·) f) * exp (-(n:ℝ)*(c*penalty150 d q))

lemma frac (hd : 0 < d) (hz : coreZone150 d q) :
    0 ≤ fraction d q ∧ fraction d q ≤ 1 := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hℓ : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  have hr : (q:ℝ)*log d / (d:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [(le_div_iff₀ hq).mp hz.2.1,hq]
  unfold fraction
  exact ⟨div_nonneg (sub_nonneg.mpr hr) (by norm_num),
    by linarith only [show 0 ≤ (q:ℝ)*log d / d by positivity]⟩

lemma charge_limit (h : n*d = 2*m) (hc : c ≤ 1/64) (hq : 2 ≤ q) :
    charge q m (fraction d q) ≤ exp (budget (Fin q) m) * (1-1/(q:ℝ))^m *
      exp (-(n:ℝ)*(c*penalty150 d q)) := by
  have hm : (n:ℝ)*d = 2*m := by exact_mod_cast h
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have he : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num) h1)
  rw [charge,base,mul_pow,←mul_assoc,←exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hx : (m:ℝ)*(-penalty q (fraction d q)) =
      -(n:ℝ)*(1/64*penalty150 d q) := by
    rw [show (m:ℝ) = n*(d:ℝ)/2 by linarith only [hm]]
    unfold fraction penalty penalty150
    ring
  rw [hx]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hc
    (by unfold penalty150; positivity)) (by simp)

lemma split_deals {P U W : Deals (Fin n) d m → Prop} (h : ∀ e, P e → U e ∨ W e) :
    prob P ≤ prob U + prob W := by
  have he : univ.filter P ⊆ univ.filter U ∪ univ.filter W := by
    intro e he
    rcases h e (mem_filter.mp he).2 with hu|hw
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
  simp_rw [prob_cast145]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

lemma single_bad (hd : 0 < d) (hz : coreZone150 d q) (hn : 4*(d+1) ≤ n)
    (h : n*d = 2*m) (hc : c ≤ 1/64) (f : Fin n → Fin q)
    (hr : balanced (fraction d q) (classes f) →
    prob (fun e : Deals (Fin n) d m => simpleBad f e ∧ routine (fraction d q) f e) ≤
    prob (d:=d) (m:=m) (succeeds (· ≠ ·) f) * exp (-(n:ℝ)*(c*penalty150 d q))) :
    uniform d (fun G => bad150 q n G f) ≤
      exp (4*(d:ℝ)^2) * (((q:ℝ)^2+1) *
      (exp (budget (Fin q) m) * (1-1/(q:ℝ))^m * exp (-(n:ℝ)*(c*penalty150 d q)))) := by
  have h' : Fintype.card (Fin n)*d = 2*m := by simpa using h
  have hp : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hm : 0 < m := by have := Nat.mul_pos hp hd; omega
  have ht := SimpleBM50.conditioning hd h' (by simpa using hn) (fun G => bad150 q n G f)
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at ht
  have hq := hz.1
  have hw := distinct148 (ModeBE50.law (HistBE50.total f) hp) (by omega)
  have hu := (MatchBF50.upper (· ≠ ·) f h' hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) (exp_pos _).le)
  have hs : ∀ e : Deals (Fin n) d m, simpleBad f e →
      (succeeds (· ≠ ·) f e ∧ ¬routine (fraction d q) f e) ∨
      (simpleBad f e ∧ routine (fraction d q) f e) := by
    intro e he
    by_cases hr : routine (fraction d q) f e
    · exact Or.inr ⟨he,hr⟩
    exact Or.inl ⟨fun k => he.2.1 _ _ ((EdgeBL50.adjacent he.1).mpr
      ⟨(k,false),rfl,rfl⟩),hr⟩
  refine ht.trans (mul_le_mul_of_nonneg_left ((split_deals hs).trans ?_) (exp_pos _).le)
  rw [add_mul,one_mul]
  refine add_le_add ((excluded h hm hq (frac hd hz).1 (frac hd hz).2 f).trans
    (mul_le_mul_of_nonneg_left (charge_limit h hc hq) (sq_nonneg _))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
  by_cases hb : balanced (fraction d q) (classes f)
  · exact hr hb
  simp [prob,routine,hb]
  positivity

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.single_bad
