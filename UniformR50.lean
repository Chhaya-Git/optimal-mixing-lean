module
public import WitnessR50

@[expose] public section

/-! Count the proposals and sum the failure probabilities for
a single exposure scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace UniformR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open ScaleR50 ProposalR50 WitnessR50

def error (n q : ℕ) (H z A : ℝ) :=
  ((q:ℝ)^(n+1)*8^n) * penalty n H z A

lemma count :
    Fintype.card (Index V C) = Fintype.card C ^ (Fintype.card V+1) * 8^Fintype.card V := by
  simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_finset]
  rw [pow_succ,show (8:ℕ) = 2*2*2 by decide,mul_pow,mul_pow]
  ring

variable [Nonempty V]

theorem uniform (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R) :
    prob (d/Fintype.card V) (fun s : Sample V => Bad (graph s) C m d r H z) ≤
      error (Fintype.card V) (Fintype.card C) H z A := by
  have hp := div_nonneg L.degree (Nat.cast_nonneg (Fintype.card V))
  have h := TrialsT50.union hp L.density.le (univ : Finset (Index V C))
    (f:=witness m d r H z) (B:=fun s => Bad (graph s) C m d r H z)
    (fun _ hs => WitnessR50.find L hs)
  refine h.trans (le_trans (sum_le_sum (g:=fun _ =>
    penalty (Fintype.card V) H z A) fun x _ =>
      ProposalR50.single L x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,count]
  simp [error]

end UniformR50
#print axioms UniformR50.count
#print axioms UniformR50.uniform
