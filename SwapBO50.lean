module
public import TiltBO50

@[expose] public section

/-! Exponential tilting on independent slot labels and transfer to a prescribed histogram. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB
namespace SwapBO50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s : ℕ} {ℓ r x y u B z : ℝ}

open TiltBO50 MatchBF50 ModeBE50 HistBE50

def score (a b : I → ℝ) (g : Slots m → I) :=
  ∑ i : Fin m, pair a b (g (i,false)) (g (i,true))

omit [Fintype I] in
lemma block (a b : I → ℝ) (z : ℝ) (p : I → ℝ) (w : Fin m → I × I) :
    DrawO50.weight p (pairs m I w) * exp (z*score a b (pairs m I w)) =
      ∏ i, p (w i).1*p (w i).2*exp (z*pair a b (w i).1 (w i).2) := by
  rw [DrawO50.weight,Fintype.prod_prod_type,score,mul_sum,Real.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm (p _) (p _)]
  rfl

lemma iid (a b : I → ℝ) (z : ℝ) (p : I → ℝ) (m : ℕ) :
    (∑ w : Slots m → I, DrawO50.weight p w * exp (z*score a b w)) = mgf p a b z ^ m := by
  rw [← Equiv.sum_comp (pairs m I)]
  simp only [block]
  have he := DrawO50.factor (fun _ : Fin m => fun i : I × I =>
    p i.1*p i.2*exp (z*pair a b i.1 i.2))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  unfold mgf
  convert he using 1
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

lemma tail (h : DrawO50.Law p) (a b : I → ℝ) (m : ℕ) (hz : 0 ≤ z) (x : ℝ) :
    (∑ w : Slots m → I with x < score a b w, DrawO50.weight p w) ≤
      mgf p a b z ^ m / exp (z*x) := by
  rw [le_div_iff₀ (exp_pos _),sum_mul,← iid]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun w _ _ => mul_nonneg (DrawO50.positive h w) (exp_pos _).le))
  exact fun w hw => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2.le hz)) (DrawO50.positive h w)

def high (a b : I → ℝ) (x : ℝ) (w : Slots m → I) := x < score a b w

lemma filters {A : Type*} {P Q : A → Prop} {u v : Fintype A}
    {p : DecidablePred P} {q : DecidablePred Q} (h : ∀ x, P x ↔ Q x) :
    @Finset.filter A P p (@univ A u) = @Finset.filter A Q q (@univ A v) := by
  have h₁ : u=v := Subsingleton.elim _ _
  subst v
  have h₂ : P=Q := funext fun x => propext (h x)
  subst Q
  exact congrArg (fun t => @Finset.filter A P t (@univ A u)) (Subsingleton.elim _ _)

theorem transfer (a b : I → ℝ) (g : V → I) (h : Fintype.card V*d = 2*m)
    (hm : 0 < m) (x : ℝ) (hz : 0 ≤ z) :
    prob (fun e : Deals V d m => x < score a b (g ∘ source e)) ≤
      exp (budget I m) * (mgf (empirical (freq g) (Fintype.card V)) a b z ^ m / exp (z*x)) := by
  have hd : 0 < d := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have hn : 0 < Fintype.card V := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have he := SampleBE50.upper (g ∘ Prod.fst) (high a b x)
    (Fintype.equivOfCardEq (SlotsBF50.size h)) (by rw [slots]; omega)
  have hp : empirical (freq (g ∘ (Prod.fst : V × Fin d → V))) (Fintype.card (Slots m)) =
      empirical (freq g) (Fintype.card V) := by
    funext i
    rw [stubs,slots,← h,empirical,empirical,Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_right _ _ (by positivity)
  rw [hp,slots] at he
  rw [prob,SlotsBF50.count h]
  refine (le_trans ?_ he).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  · apply le_of_eq
    congr 3
    exact filters (fun _ => Iff.rfl)
  refine le_trans ?_ (tail (ModeBE50.law (HistBE50.total g) hn) a b m hz x)
  apply le_of_eq
  refine sum_congr ?_ fun _ _ => rfl
  exact filters (fun _ => Iff.rfl)

end SwapBO50
#print axioms SwapBO50.transfer
