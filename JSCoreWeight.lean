module
public import JSCoreRate

@[expose] public section

/-! The exponentially tilted endpoint experiment. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset SlotsBF50 MatchBF50
set_option maxHeartbeats 2500000

variable {q n m d : ℕ} {p : Fin q → ℝ} {a : ℝ}

def hits (i j : Fin q) (w : Slots m → Fin q) : ℝ :=
  ∑ k : Fin m, if (w (k,false),w (k,true)) = (i,j) then (1:ℝ) else 0

def sparse (a : ℝ) (p : Fin q → ℝ) (i j : Fin q) (w : Slots m → Fin q) : Prop :=
  SlotsBF50.allowed (· ≠ ·) w ∧ hits i j w ≤ m * cap a (max (p i) (p j)) q

def atom (p : Fin q → ℝ) (z : Fin q × Fin q) : ℝ :=
  if z.1 ≠ z.2 then p z.1*p z.2 else 0

def token (a : ℝ) (i j : Fin q) (z : Fin q × Fin q) :=
  exp ((-θ a)*(if z = (i,j) then 1 else 0))

lemma token_sum (a : ℝ) (p : Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) :
    (∑ z, atom p z * token a i j z) =
      MatchBF50.total (· ≠ ·) p - p i * p j * (1-exp (-θ a)) := by
  rw [show MatchBF50.total (· ≠ ·) p = (∑ z, atom p z) by unfold MatchBF50.total atom; refine sum_congr (by ext; simp) fun z _ => ?_; by_cases he : z.1 = z.2 <;> simp [he]]
  rw [←sum_erase_add _ _ (mem_univ (i,j)),←sum_erase_add _ (atom p) (mem_univ (i,j))]
  have he : ∀ z ∈ (univ : Finset (Fin q × Fin q)).erase (i,j),
      atom p z * token a i j z = atom p z := by
    intro z hz
    simp [token, (mem_erase.mp hz).1]
  rw [sum_congr rfl he,show atom p (i,j) = p i*p j by simp [atom,hij],
    show token a i j (i,j) = exp (-θ a) by simp [token]]
  ring

lemma tilted_core (a : ℝ) (p : Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) :
    (∑ w : Slots m → Fin q with SlotsBF50.allowed (· ≠ ·) w,
        DrawO50.weight p w * exp ((-θ a) * hits i j w)) =
      (MatchBF50.total (· ≠ ·) p - p i * p j * (1-exp (-θ a)))^m := by
  rw [sum_filter,← Equiv.sum_comp (pairs m (Fin q)),←token_sum _ _ hij]
  have hf := DrawO50.factor (fun _ : Fin m => fun z => atom p z * token a i j z)
  rw [prod_const,card_univ,Fintype.card_fin] at hf
  refine Eq.trans ?_ hf
  refine sum_congr (by ext; simp) fun w _ => ?_
  have hr {P : Prop} [Decidable P] (x y : ℝ) : (if P then x*y else 0) = (if P then x else 0)*y := by split <;> simp
  rw [hr,MatchBF50.term,prod_mul_distrib,hits,mul_sum,Real.exp_sum]
  congr 1
  · refine prod_congr (by ext; simp) fun k _ => ?_
    by_cases he : (w k).1 = (w k).2 <;> simp [atom,he]

lemma sparse_weight (hp : DrawO50.Law p) (hq : 2 ≤ q) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : balanced a p) {i j : Fin q} (hij : i ≠ j) :
    (∑ w : Slots m → Fin q with sparse a p i j w, DrawO50.weight p w) ≤
      (base q a)^m := by
  let K := exp (θ a * cap a (max (p i) (p j)) q)
  have hk : 0 < K := exp_pos _
  have hnn : 0 ≤ MatchBF50.total (· ≠ ·) p - p i * p j * (1-exp (-θ a)) := by
    rw [←token_sum _ _ hij]
    refine sum_nonneg fun z _ => mul_nonneg ?_ (exp_pos _).le
    unfold atom
    split
    · exact mul_nonneg (hp.1 _) (hp.1 _)
    exact le_rfl
  have hk' : (MatchBF50.total (· ≠ ·) p - p i * p j * (1-exp (-θ a))) * K ≤ base q a := by
    unfold K
    rcases le_total (p i) (p j) with h|h
    · rw [max_eq_right h,mul_comm (p i) (p j)]
      exact tilt hp hq ha hu hb j i
    rw [max_eq_left h]
    exact tilt hp hq ha hu hb i j
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hnn hk.le) hk' m)
  rw [mul_pow,←tilted_core a p hij,sum_mul]
  have hs : univ.filter (sparse a p i j (m:=m)) ⊆ univ.filter (SlotsBF50.allowed (· ≠ ·)) :=
    fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun w _ _ => mul_nonneg (mul_nonneg (DrawO50.positive hp w) (exp_pos _).le)
      (pow_nonneg hk.le _)))
  apply sum_le_sum
  intro w hw
  rw [mul_assoc,←exp_nat_mul,←exp_add]
  have hh := (mem_filter.mp hw).2.2
  have ht : 0 ≤ θ a := by unfold θ; positivity
  exact le_mul_of_one_le_right (DrawO50.positive hp w)
    (one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hh ht]))

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.sparse_weight
