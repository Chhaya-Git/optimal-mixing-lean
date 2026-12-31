module
public import BudgetBV50

@[expose] public section

/-! The large sparse coordinates fit into an alphabet of at most nine times the degree. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace SpikesBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open BudgetBV50 GridBS50

def zeros (f : V → ℝ) := univ.filter (fun x => f x=0)

structure Spike (f : V → ℝ) (d : ℕ) (ℓ : ℝ) : Prop where
  norm : energy f ≤ 1024*Fintype.card V
  high : ∀ x, f x ≠ 0 → ℓ^24 ≤ |f x|
  cap : ∀ x, |f x| ≤ BudgetBV50.cap d ℓ
  integral : ∀ x, NetBS50.integral (f x)

def alphabet (d : ℕ) (ℓ : ℝ) := ⌊cap d ℓ⌋₊

def emptyLabel (k : ℕ) : Label k := (false,⟨0,Nat.succ_pos _⟩)

lemma encode (W : Spike f d ℓ) :
    ∃ u : V → Label (alphabet d ℓ), GridBS50.val ∘ u = f ∧
      ∀ x ∈ zeros f, u x=emptyLabel _ := by
  have he (x : V) : ∃ t : Label (alphabet d ℓ), GridBS50.val t=f x ∧
      (f x=0 → t=emptyLabel _) := by
    by_cases hx : f x=0
    · exact ⟨emptyLabel _,by simp [GridBS50.val,emptyLabel,hx],fun _ => rfl⟩
    have hi : |f x| ≤ alphabet d ℓ := by
      obtain ⟨j,hj⟩ := W.integral x
      rw [hj]
      exact Nat.cast_le.mpr (Nat.le_floor ((le_of_eq hj.symm).trans (W.cap x)))
    obtain ⟨t,ht⟩ := NetBS50.encode (W.integral x) hi
    exact ⟨t,ht,fun h => (hx h).elim⟩
  choose u hu using he
  exact ⟨u,funext (fun x => (hu x).1),fun x hx => (hu x).2 (mem_filter.mp hx).2⟩

variable (H : Range (Fintype.card V) d q ℓ)
include H

lemma size : Fintype.card (Label (alphabet d ℓ)) ≤ 9*d := by
  have hd := H.data.hd
  have hu : 10^6*ℓ^24 ≤ d := H.data.log ▸ MarginU50.power H.data.min (by decide : 24 ≤ 100)
  have he : ℓ^12 ≤ √(d:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,show 12*2=24 by decide]
    linarith only [hu,hd]
  have ha : (alphabet d ℓ:ℝ) ≤ d := by
    refine (Nat.floor_le (show 0 ≤ cap d ℓ by unfold cap;positivity)).trans ?_
    rw [cap]
    exact (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans_eq (by rw [← sq,Real.sq_sqrt hd.le])
  simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact_mod_cast (show (2:ℝ)*(alphabet d ℓ+1) ≤ 9*d by linarith [H.data.high,H.data.hl])

omit H in
lemma density (W : Spike f d ℓ) :
    ℓ^48*((zeros f)ᶜ.card:ℝ) ≤ 1024*Fintype.card V := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ W.norm
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ (zeros f)ᶜ) (fun _ _ _ => sq_nonneg _))
  intro x hx
  have hn : f x≠0 := by simpa [zeros] using hx
  simpa only [← pow_mul,show 24*2=48 by decide,sq_abs] using
    pow_le_pow_left₀ (by positivity) (W.high x hn) 2

theorem support (W : Spike f d ℓ) :
    Fintype.card V ≤ (2:ℝ)*(zeros f).card ∧
    8*ℓ*((zeros f)ᶜ.card:ℝ) ≤ BudgetBV50.bound (Fintype.card V) ℓ := by
  have hl := H.data.hℓ
  have he : 8192*ℓ^29 ≤ ℓ^48 := by
    have hr : 1 ≤ ℓ := by linarith [H.data.hl]
    linarith only [mul_le_mul_of_nonneg_right H.data.min (by positivity : 0 ≤ ℓ^29),
      pow_le_pow_right₀ hr (by decide : 30 ≤ 48),show 0 ≤ ℓ^29 by positivity]
  have hs := (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg ((zeros f)ᶜ.card : ℕ))).trans (density W)
  constructor
  · have ht : ((zeros f)ᶜ.card:ℝ)+(zeros f).card=Fintype.card V := by
      exact_mod_cast Finset.card_compl_add_card (zeros f)
    linarith only [hs,ht,H.data.hn,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) ((zeros f)ᶜ.card))
      (one_le_pow₀ (n:=29) (by linarith [H.data.hl] : 1 ≤ ℓ))]
  rw [BudgetBV50.bound,le_div_iff₀ (by positivity)]
  linarith only [hs]

end SpikesBV50
#print axioms SpikesBV50.support
