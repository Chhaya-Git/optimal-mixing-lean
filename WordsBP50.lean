module
public import TailBO50

@[expose] public section

/-! A weighted union bound over finite test alphabets with one distinguished zero. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB TiltBO50 ScalarBO50 TailBO50 EnsembleY50 RangeF50
namespace WordsBP50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s q : ℕ} {ℓ r x y u B z : ℝ}

def support (o : I) (g : V → I) := univ.filter (fun x => g x ≠ o)

def token (o : I) (r : ℝ) (i : I) := if i = o then 1 else exp (-r)

lemma rate (o : I) (r : ℝ) : ∑ i, token o r i ≤ exp (Fintype.card I*exp (-r)) := by
  refine le_trans ?_ (add_one_le_exp _)
  have he (i : I) : token o r i ≤ exp (-r) + if i=o then 1 else 0 := by
    by_cases hi : i=o <;> simp [token,hi,(exp_pos _).le]
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  simp [sum_add_distrib]

omit [Fintype I] in
lemma weight (o : I) (r : ℝ) (g : V → I) :
    exp (-r*(support o g).card) = ∏ x, token o r (g x) := by
  rw [mul_comm,exp_nat_mul,← prod_const, support,prod_filter]
  exact prod_congr rfl fun i _ => by simp [token]

lemma sum (V : Type*) [Fintype V] (o : I) (r : ℝ) :
    (∑ g : V → I, exp (-r*(support o g).card)) ≤
      exp (Fintype.card V*(Fintype.card I*exp (-r))) := by
  simp only [weight]
  rw [DrawO50.factor (fun _ : V => token o r),prod_const,card_univ,exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold token;split <;> positivity) (rate o r) _

theorem union (d : ℕ) (o : I) (r : ℝ) {P : Network V → Prop}
    (Q : (V → I) → Network V → Prop)
    (w : ∀ G, P G → ∃ g, Q g G)
    (h : ∀ g, uniform d (Q g) ≤ exp (x-r*(support o g).card)) :
    uniform d P ≤ exp (x+Fintype.card V*(Fintype.card I*exp (-r))) := by
  refine (UnionH50.union d univ Q (fun G hg =>
    (w G hg).imp (fun g h => ⟨mem_univ g,h⟩))).trans ?_
  refine (sum_le_sum (fun g _ => h g)).trans ?_
  simp only [sub_eq_add_neg,← neg_mul,exp_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (WordsBP50.sum V o r) (exp_pos _).le

end WordsBP50
#print axioms WordsBP50.union
