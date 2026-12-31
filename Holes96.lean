module
public import Mask96
public import ProposalR50

@[expose] public section

/-! A masked proposal is measured in the original independent-edge law.
The uniform bound uses only the monotonicity of a missing-colour event
under removal of edges. No regularity is assumed for the masked graph. -/
noncomputable section
namespace PaperB.Masked96
open Finset Real Rare44 PlanE50 EdgesT50 ExposeT50 HolesT50 MissT50
open OuterR50 ScaleR50 ProposalR50
variable {V C : Type*} [Fintype V] [Fintype C]
    {m : ℕ} {d r H z A R : ℝ} {S : Finset V} {s : Sample V}

omit [Fintype C] in
theorem gate_mask (S : Finset V) {T : Finset V} {q : ℕ} {v : V}
    (h : DegreeR50.gate (graph s) T q d v) :
    DegreeR50.gate (graph (mask S s)) T q d v := by
  classical
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro y hy
  obtain ⟨hy,hT⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨((mask_edge S s v y).mp hy).2.2,hT⟩

theorem masked_score (hm : 2 ≤ m) (P : Plan (graph (mask S s)) C) (v : V) :
    (∑ i, exp (-alpha P (frozen P m) v i) *
      ind (miss (holes P.state.val (frozen P m) (v,i)) s)) ≤ P.score m v := by
  apply le_trans _ (ProductR50.score hm P v)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  by_cases h : miss (holes P.state.val (frozen P m) (v,i)) s
  · have hm' : miss (holes P.state.val (frozen P m) (v,i)) (mask S s) := by
      intro e he
      simp [mask,h e he]
    rw [ind_pos h,ind_pos hm']
  rw [ind_neg h]
  exact ind_nonneg _

theorem single (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
    (S : Finset V) (σ : V → C) (E : Finset V) (a : C) (T W : Finset V) :
    prob (d/Fintype.card V) (fun s => event m d r H z σ E a T W (mask S s)) ≤
      penalty (Fintype.card V) H z A := by
  have hp := div_nonneg L.degree (Nat.cast_nonneg (Fintype.card V))
  have hu := ScaleR50.cost L.density
  by_cases h : ∃ s, event m d r H z σ E a T W (mask S s)
  · obtain ⟨_,hWT,_,hs,_⟩ := h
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
    have he := ChargeR50.constant (same_mask S htu) (hσ.trans hσ'.symm)
      (hE.trans hE'.symm) (ha.trans ha'.symm)
    rw [he,← hT',← hσ']
    exact (masked_score L.threshold Q v).trans (hQ _ hv).2.le
  have hz : ∀ t, ind (event m d r H z σ E a T W (mask S t)) = 0 :=
    fun t => ind_neg (fun ht => h ⟨t,ht⟩)
  simp_rw [prob,hz,BitsT50.const]
  exact (exp_pos _).le

end PaperB.Masked96
#print axioms PaperB.Masked96.gate_mask
#print axioms PaperB.Masked96.masked_score
#print axioms PaperB.Masked96.single
