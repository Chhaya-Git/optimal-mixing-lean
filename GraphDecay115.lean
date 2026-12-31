module
public import FiniteTotal115
public import GraphAverage115

@[expose] public section

/-! At fixed degree, conditioning on simplicity costs a constant.
Restrict the size filter to those sizes with an even number of ports. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter

theorem graph_decay115 {a d : ℕ} {C δ : ℝ} {W : ℕ → ℝ} {L : Filter ℕ}
    (hL : L ≤ atTop) (hδ : 0 < δ) (hw : ∀ᶠ n in L, 0 ≤ W n)
    (hb : ∀ᶠ n in L, exp (-4*(d:ℝ)^2)*W n ≤ penalty115 a d n*exp ((n:ℝ)*(C-δ))) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*C)*W n) L (nhds 0) := by
  have ht := normalized_decay115 (A:=a*a^d) (B:=a*a) (d:=d) (C:=C)
    (W:=fun n => exp (-4*(d:ℝ)^2)*W n) hL hδ
    (hw.mono fun _ h => mul_nonneg (exp_pos _).le h) hb
  have h := ht.const_mul (exp (4*(d:ℝ)^2))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [mul_left_comm]
  congr 1
  rw [←mul_assoc,←exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]

def evenSizes115 (d : ℕ) := Filter.atTop ⊓ Filter.principal {n : ℕ | Even (n*d)}

theorem evenSizes115.infinite (d : ℕ) : (evenSizes115 d).NeBot := by
  rw [evenSizes115,←frequently_iff_neBot,frequently_atTop]
  exact fun n => ⟨n+n,by omega,⟨n*d,add_mul n n d⟩⟩

theorem evenSizes115.le (d : ℕ) : evenSizes115 d ≤ Filter.atTop := inf_le_left

theorem evenSizes115.room (d : ℕ) :
    ∀ᶠ n in evenSizes115 d, 4*(d+1) ≤ n ∧ ∃ m : ℕ, n*d = 2*m := by
  rw [evenSizes115,eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (4*(d+1))] with n hn he
  obtain ⟨m,hm⟩ := he
  exact ⟨hn,m,hm.trans (two_mul m).symm⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.graph_decay115
#print axioms PaperB.Overlap107.evenSizes115.infinite
#print axioms PaperB.Overlap107.evenSizes115.le
#print axioms PaperB.Overlap107.evenSizes115.room
