module
public import Bulk62

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Cut62
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61
variable {a w u r ℓ m C₀ P : ℝ}

def Averages (f : V → ℝ) (m w P : ℝ) :=
  ∀ S : Finset V, P ≤ S.card → |∑ x ∈ S, (f x - m)| ≤ S.card * (m/2+w)

lemma limit_rows (hP : 0 < P) {q : V → ℝ}
    (h : ∀ S : Finset V, P ≤ S.card → ∑ x ∈ S, q x ≤ S.card * u) :
    ((univ.filter fun x => u < q x).card : ℝ) < P := by
  let S := univ.filter fun x => u < q x
  by_contra! k
  change P ≤ (S.card : ℝ) at k
  have e : S.Nonempty := card_pos.mp (by exact_mod_cast (hP.trans_le k))
  have b := sum_lt_sum_of_nonempty e fun x hx => (mem_filter.mp hx).2
  exact (h S k).not_gt (by simpa using b)

lemma outside (hc : Averages f m w P) (hP : 0 < P) :
    ∃ X : Finset V, (X.card : ℝ) ≤ 2*P ∧ ∀ x ∉ X, |f x - m| ≤ m/2+w := by
  have a := limit_rows hP (q:=fun x => f x - m) (u:=m/2+w)
    (fun s hs => (abs_le.mp (hc s hs)).2)
  have b := limit_rows hP (q:=fun x => -(f x - m)) (u:=m/2+w) (by
    intro s hs
    rw [sum_neg_distrib]
    exact neg_le.mp (abs_le.mp (hc s hs)).1)
  let A := univ.filter fun x => m/2+w < f x - m
  let B := univ.filter fun x => m/2+w < -(f x - m)
  refine ⟨A ∪ B,?_,?_⟩
  · have h : ((A ∪ B).card : ℝ) ≤ A.card + (B.card : ℝ) := by
      exact_mod_cast card_union_le A B
    change (A.card : ℝ) < P at a
    change (B.card : ℝ) < P at b
    linarith
  intro x hx
  simp only [A,B,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hx
  exact abs_le.mpr ⟨neg_le.mp hx.2,hx.1⟩

end Cut62
