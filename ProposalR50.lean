module
public import ScaleR50

@[expose] public section

/-! One proposed colouring, ban, frozen set and set of centres.
The mark and pins enter only through the frozen set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace ProposalR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50 DegreeR50 ScaleR50

def event (m : ℕ) (d r H z : ℝ) (σ : V → C) (E : Finset V) (a : C)
    (T W : Finset V) (s : Sample V) :=
  W ⊆ T ∧ (T.card:ℝ) ≤ r ∧ H*Fintype.card V/2 ≤ W.card ∧
  ∃ P : Plan (graph s) C, P.state.val = σ ∧ P.extra = E ∧ P.ban = a ∧
    frozen P m = T ∧
    ∀ v ∈ W, gate (graph s) T (Fintype.card C) d v ∧ P.score m v < z

def penalty (n : ℕ) (H z A : ℝ) := exp (-(exp A * (H*n/2*z))/2)

variable (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
include L

theorem single (σ : V → C) (E : Finset V) (a : C) (T W : Finset V) :
    prob (d/Fintype.card V) (event m d r H z σ E a T W) ≤ penalty (Fintype.card V) H z A := by
  have hp := div_nonneg L.degree (Nat.cast_nonneg (Fintype.card V))
  have hu := cost L.density
  by_cases h : ∃ s, event m d r H z σ E a T W s
  · obtain ⟨s,hWT,_,hs,_⟩ := h
    have he : exp (-(exp A * (W.card*z))/2) ≤ penalty (Fintype.card V) H z A := by
      rw [penalty,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs L.positive) (exp_pos A).le]
    refine le_trans ?_ he
    refine TrialsT50.proposal (σ:=σ) hp L.density.le (hp.trans hu.1) hu.2
      L.truncation L.distance L.small hWT ?_
    rintro t ⟨_,hr,_,P,hσ,hE,ha,hT,hP⟩
    refine ⟨alpha P T,?_,?_,?_⟩
    · intro v hv
      have hg := (hP v hv).1
      rw [← hT] at hr hg ⊢
      exact ScaleR50.expense L P hr hg
    · intro v _ i
      rw [← hT]
      exact ChargeR50.nonneg L.threshold P v i
    rintro u ⟨_,_,_,Q,hσ',hE',ha',hT',hQ⟩ htu v hv
    have he := ChargeR50.constant htu (hσ.trans hσ'.symm) (hE.trans hE'.symm)
      (ha.trans ha'.symm)
    rw [he,← hT',← hσ']
    exact (ProductR50.score L.threshold Q v).trans (hQ _ hv).2.le
  have hz : ∀ t, ind (event m d r H z σ E a T W t) = 0 :=
    fun t => ind_neg (fun ht => h ⟨t,ht⟩)
  simp_rw [prob,hz,BitsT50.const]
  exact (exp_pos _).le

end ProposalR50
#print axioms ProposalR50.single
