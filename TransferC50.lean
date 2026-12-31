module
public import ColumnsC50

@[expose] public section

/-! A set of rows carrying too little mass must be small.
Only the lower estimate for unweighted pairs is needed. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Frame45 AtomBudget50 Usage50
namespace TransferC50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {S T : Finset V} {q : ℕ} {K ℓ D R : ℝ}

open CutsC50

variable [Nonempty V]

theorem cut (hq : 0 < q) (hl : 1 < ℓ) (hr : 0 ≤ R)
    (hd : Lower G ℓ D) (h₁ : 32 * D * R ≤ log ℓ)
    (h₂ : 3200000 * D * (cap R)^2 * q ≤ exp ℓ) :
    Column50.Cut G q R ℓ := by
  intro p hp h
  rw [mass_eq_card]
  let S := univ.filter (low G ℓ p)
  have hl' : 0 < ℓ := by linarith
  have hlog : 0 < log ℓ := log_pos hl
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hc : 0 < cap R := by unfold cap; positivity
  have hq' : 0 < (q:ℝ) := by positivity
  by_contra! h'
  change ℓ * Fintype.card V < 100000 * (cap R)^2 * q * S.card at h'
  have hs : 0 < (S.card:ℝ) := pos_of_mul_pos_right
    ((mul_pos hl' hn).trans h') (by positivity)
  have hS : 32 * D * ℓ * Fintype.card V < exp ℓ * S.card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 100000 * (cap R)^2 * q by positivity)
    have he := mul_le_mul_of_nonneg_right h₂ (mul_pos hl' hn).le
    have hu := mul_lt_mul_of_pos_left h' (exp_pos ℓ)
    linarith only [he,hu]
  have h₃ := ColumnsC50.mass hd hl' hS hs hr h₁ hp
  have h₄ := ColumnsC50.weighted G S ℓ (fun y => (hp y).1)
  have h₅ : (∑ v ∈ S, ∑ y ∈ G.nb v, p y) ≤ S.card * (4*log ℓ) := by
    have he := sum_le_sum (s:=S) (f:=fun v => ∑ y ∈ G.nb v, p y)
      (g:=fun _ => 4*log ℓ) fun v hv => (mem_filter.mp hv).2.le
    rwa [sum_const,nsmul_eq_mul] at he
  linarith only [h₄,mul_le_mul_of_nonneg_left h hs.le,mul_le_mul_of_nonneg_left h₃ hs.le,
    mul_le_mul_of_nonneg_left h₅ hn.le,mul_pos (mul_pos hlog hs) hn]

end TransferC50
#print axioms TransferC50.cut
