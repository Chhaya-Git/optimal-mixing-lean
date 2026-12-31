module
public import BinomialI50

@[expose] public section

/-! Union over both the vertex set and the prescribed internal edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace SpansI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open EnsembleY50
variable {s t : ℕ}

def spans (s t : ℕ) (G : Network V) :=
  ∃ A : Finset V, A.card = s ∧ 2*t ≤ G.incid A

lemma single (A : Finset V) (ha : A.card = s)
    (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hs : 0 < s) (ht : 0 < t) (hm : 4*t ≤ Fintype.card V*d) :
    uniform d (HitI50.many (keys A) t) ≤
      (2*exp 1*d*(s:ℝ)^2/(Fintype.card V*(t:ℝ)))^t := by
  let r := (s:ℝ)^2/(2*t)
  have hr : 0 < r := by unfold r; positivity
  have he : (keys A).card ≤ (t:ℝ)*r := by
    have hu : 2*((keys A).card:ℝ) ≤ (s:ℝ)^2 := by
      exact_mod_cast (InternalZ50.size A).le.trans (by rw [ha,pow_two]; gcongr; omega)
    unfold r
    field_simp
    linarith
  refine (HitI50.tail _ hd hn hm).trans ?_
  refine (mul_le_mul_of_nonneg_right (BinomialI50.choose _ hr he) (by positivity :
    0 ≤ (4*(d:ℝ)/Fintype.card V)^t)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  unfold r
  ring

theorem bound (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hs : 0 < s) (ht : 0 < t) (hm : 4*t ≤ Fintype.card V*d) :
    uniform d (spans (V:=V) s t) ≤
      (exp 1*Fintype.card V/(s:ℝ))^s * (2*exp 1*d*(s:ℝ)^2/(Fintype.card V*(t:ℝ)))^t := by
  let S := (univ : Finset V).powersetCard s
  have hv : ∀ G : Network V, spans s t G → ∃ A ∈ S, HitI50.many (keys A) t G := by
    rintro G ⟨A,hA,h⟩
    rw [InsideI50.incid] at h
    exact ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hA⟩,show t ≤ (encode G ∩ keys A).card by omega⟩
  refine (UnionH50.union d S (fun A => HitI50.many (keys A) t) hv).trans ?_
  refine le_trans (sum_le_sum fun A hA =>
    single A (mem_powersetCard.mp hA).2 hd hn hs ht hm) ?_
  unfold S
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hv' : 0 < Fintype.card V := by omega
  rw [mul_div_assoc]
  exact BinomialI50.choose _ (by positivity) (by rw [card_univ]; field_simp; exact le_rfl)

end SpansI50
#print axioms SpansI50.single
#print axioms SpansI50.bound
