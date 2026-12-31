module
public import UniformR50

@[expose] public section

/-! A simple numerical condition buys an exponential margin
before conditioning on regularity. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace SmallR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open ScaleR50 ProposalR50 WitnessR50 UniformR50

def margin (n : ℕ) (d : ℝ) := exp (-5*n*log d)

lemma error_le {n : ℕ} (hn : 0 < n) (hd : 8 ≤ d) (hq : (q:ℝ) ≤ d)
    (he : 32 * log d ≤ exp A * H * z) :
    error n q H z A ≤ margin n d := by
  have hd₀ : 0 < d := by linarith
  have hd₁ : 1 ≤ d := by linarith
  have hc : (q:ℝ)^(n+1) * 8^n ≤ exp ((3*(n:ℝ))*log d) := by
    calc
      _ ≤ d^(n+1) * d^n := by gcongr
      _ ≤ d^(n*3) := by rw [← pow_add]; exact pow_le_pow_right₀ hd₁ (by omega)
      _ = _ := by
        rw [show 3*(n:ℝ) = ((n*3:ℕ):ℝ) by push_cast; ring,exp_nat_mul,exp_log hd₀]
  unfold error penalty margin
  refine le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

variable [Nonempty V]

theorem rare (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
    (hd : 8 ≤ d) (hq : (Fintype.card C:ℝ) ≤ d) (he : 32 * log d ≤ exp A * H * z) :
    prob (d/Fintype.card V) (fun s : Sample V => Bad (graph s) C m d r H z) ≤
      margin (Fintype.card V) d :=
  (uniform L).trans (error_le Fintype.card_pos hd hq he)

end SmallR50
#print axioms SmallR50.rare
