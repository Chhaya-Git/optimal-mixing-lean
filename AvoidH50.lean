module
public import ClassesH50

@[expose] public section

/-! A common estimate for both thresholds on the number of
non-neighbours. Independence of the selected set is unnecessary. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace AvoidH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50 Rare44
variable {a F c : ℝ}

def Good (G : Network V) (a b : ℝ) :=
  ∀ S : Finset V, a ≤ S.card → mass (CoverB50.avoid G S) ≤ a+1+b

def test (A B : Finset V) (a b : ℝ) :=
  Disjoint A B ∧ (a ≤ A.card ∧ (A.card:ℝ) ≤ a+1) ∧ (b ≤ B.card ∧ (B.card:ℝ) ≤ b+1)

lemma witness (ha : 0 ≤ a) (hb : 0 ≤ x) (h : ¬Good G a x) :
    ∃ A B, test A B a x ∧ lonely A B G := by
  unfold Good at h
  push Not at h
  obtain ⟨S,hS,ht⟩ := h
  obtain ⟨A,hA,h₁,h₂⟩ := UnionH50.extract S hS ha
  let U := univ.filter (CoverB50.avoid G S)
  have hu : x ≤ ((U \ A).card:ℝ) := by
    have hv : mass (CoverB50.avoid G S) = (U.card:ℝ) := mass_eq_card _
    have hx : (U.card:ℝ) ≤ (U \ A).card + (A.card:ℝ) := by
      exact_mod_cast (card_le_card (subset_union_left (s₁:=U) (s₂:=A))).trans_eq
        (card_sdiff_add_card _ _).symm
    linarith
  obtain ⟨B,hB,h₃,h₄⟩ := UnionH50.extract (U \ A) hu hb
  have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hB hy)).2 hx
  refine ⟨A,B,⟨hd,⟨h₁,h₂⟩,h₃,h₄⟩,fun v hv y hy he => ?_⟩
  have h' := (mem_filter.mp (mem_sdiff.mp (hB hy)).1).2
  exact h' v ((G.sym _ _).mp he) (hA hv)

structure Params (n d : ℕ) (ℓ a t F c : ℝ) : Prop where
  nonneg : 0 ≤ a
  upper : a ≤ 2*scale n d ℓ
  mean : (d:ℝ)/n * a = t
  positive : 0 < F
  bound : F ≤ ℓ/4
  charge : 0 ≤ c
  gap : 10 ≤ c*F
  entropy : n*exp (-(t-2-c)) ≤ c*F/2*size n d ℓ

variable (D : Data n d ℓ) (P : Params n d ℓ a t F c)
include D P

lemma mean : t ≤ 2*ℓ := by
  have he := mul_le_mul_of_nonneg_left P.upper (show 0 ≤ (d:ℝ)/n by positivity)
  rw [P.mean] at he
  refine he.trans_eq ?_
  have hd := D.hd
  have hn := D.hn
  unfold scale
  field_simp

lemma volume : (a+1)+(F*size n d ℓ+1) ≤ ℓ*size n d ℓ := by
  have h₀ : 0 ≤ size n d ℓ := by linarith [D.size_one]
  have ht := mul_le_mul_of_nonneg_right P.bound h₀
  linarith only [ht,mul_le_mul_of_nonneg_right D.hl h₀,
    P.upper,D.small,D.size_one]

lemma low (ha : a ≤ x) (hm : (m:ℝ) ≤ ℓ*size n d ℓ) :
    t-2 ≤ ExchangeZ50.rate n d m * x := by
  have hp := sub_nonneg.mpr ((div_le_one D.hℓ).mpr (by linarith [D.hl] : 1 ≤ ℓ))
  have hr := mul_le_mul (D.lower hm) ha P.nonneg (by unfold ExchangeZ50.rate; positivity)
  refine le_trans ?_ hr
  rw [mul_assoc,P.mean]
  have hu := (div_le_iff₀ D.hℓ).mpr (mean D P)
  linarith only [hu,show 1/ℓ*t=t/ℓ by ring]

end AvoidH50
#print axioms AvoidH50.witness
#print axioms AvoidH50.low
