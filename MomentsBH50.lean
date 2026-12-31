module
public import ControlBH50

@[expose] public section

/-! Count ordered pairs of valid colourings and apply Cauchy–Schwarz on the support. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50 SlotsBF50
open FirstBF50 JointBG50 OverlapBG50 CancelBG50
namespace MomentsBH50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open ControlBH50

def good (I : Type*) [Fintype I] (s : ℕ) (e : Deals V d m) :=
  (singles V I s).filter (fun g => succeeds (· ≠ ·) g e)

def works (I : Type*) (e : Deals V d m) :=
  ∃ g : V → I, succeeds (· ≠ ·) g e

lemma pairs (e : Deals V d m) (I : Type*) [Fintype I] (s : ℕ) :
    ((good I s e).card:ℝ)^2 ≤
      ((doubles V I s).filter (fun g => succeeds both g e)).card := by
  let join := fun a : (V → I) × (V → I) => fun v => (a.1 v,a.2 v)
  have hi : Function.Injective join := by
    intro a b h
    exact Prod.ext (funext fun v => congrArg Prod.fst (congrFun h v))
      (funext fun v => congrArg Prod.snd (congrFun h v))
  rw [pow_two,← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn join ?_ hi.injOn
  rintro ⟨g,h⟩ hx
  obtain ⟨hg,hh⟩ := mem_product.mp hx
  obtain ⟨hs,hg⟩ := mem_filter.mp hg
  obtain ⟨ht,hh⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,fun j => ⟨hg j,hh j⟩⟩
  · exact HistBE50.mem.mp hs
  exact HistBE50.mem.mp ht

omit [Fintype I] in
lemma double_count (R : I → I → Prop) (A : Finset (V → I)) (d m : ℕ) :
    (∑ g ∈ A, prob (d:=d) (m:=m) (succeeds R g)) =
      (∑ e : Deals V d m, ((A.filter (fun g => succeeds R g e)).card:ℝ)) /
      Fintype.card (Deals V d m) := by
  rw [sum_congr rfl (fun g _ => show prob (d:=d) (m:=m) (succeeds R g) =
    (∑ e : Deals V d m, if succeeds R g e then (1:ℝ) else 0) / Fintype.card (Deals V d m) by
      rw [sum_boole];rfl),← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl (fun _ _ => sum_boole _ _)

lemma cauchy (V I : Type*) [Fintype V] [Fintype I] (s d m : ℕ) :
    (∑ g ∈ singles V I s, prob (d:=d) (m:=m) (succeeds (· ≠ ·) g))^2 ≤
      prob (V:=V) (d:=d) (m:=m) (works I) *
      (∑ g ∈ doubles V I s, prob (d:=d) (m:=m) (succeeds both g)) := by
  let E := univ.filter (works I (V:=V) (d:=d) (m:=m))
  let Y := fun e : Deals V d m => ((good I s e).card:ℝ)
  have hz := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) Y
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hz
  have he : (∑ e ∈ E, Y e) = ∑ e, Y e := by
    refine sum_subset (subset_univ _) ?_
    intro e _ he
    have h : good I s e = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro g hg
      exact he (mem_filter.mpr ⟨mem_univ _,g,(mem_filter.mp hg).2⟩)
    simp [Y,h]
  rw [he] at hz
  rw [double_count,double_count,prob,div_pow,div_mul_div_comm,pow_two (Fintype.card (Deals V d m):ℝ)]
  refine div_le_div_of_nonneg_right (hz.trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans ?_
  exact sum_le_sum (fun e _ => pairs e I s)

end MomentsBH50
#print axioms MomentsBH50.cauchy
