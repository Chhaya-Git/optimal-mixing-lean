module
public import Low97
public import Joint97
public import Constants97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

variable {d p : ℕ} {C₀ D : ℝ} {P : Ladder96 (log d) (2+4*C₀)}

theorem triangle_charge {a ℓ r n b : ℝ}
    (hl : 10^36 ≤ ℓ) (hr : r = exp ℓ) (hn : 0 ≤ n)
    (hb : r*b ≤ n/(r*ℓ^2)) (ha : 1/(2*ℓ^13) ≤ a) :
    b ≤ a/2*n := by
  have hℓ : 1 ≤ ℓ := by linarith
  have hr₀ : 0 < r := hr.symm ▸ exp_pos ℓ
  have hpow := MarginU50.power hl (by decide : 13 ≤ 100)
  rw [←hr] at hpow
  have hr₁ : 1 ≤ r := by linarith only [hpow,one_le_pow₀ hℓ (n:=13)]
  have he : 4*ℓ^13 ≤ r*ℓ^2*r :=
    calc
      _ ≤ r := by linarith only [hpow,pow_nonneg (zero_le_one.trans hℓ) 13]
      _ ≤ r*ℓ^2 := le_mul_of_one_le_right hr₀.le (one_le_pow₀ hℓ)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hr₁
  calc
    b ≤ n/(r*ℓ^2)/r := (le_div_iff₀' hr₀).mpr hb
    _ ≤ n/(4*ℓ^13) := by
      rw [show n/(r*ℓ^2)/r = n/(r*ℓ^2*r) by ring]
      exact div_le_div_of_nonneg_left hn (by positivity) he
    _ = (1/(2*ℓ^13))/2*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hn

/-- On the graph event, a legal assignment with at most n/200 marked
sites meets the small-prediction requirement at every grid point. -/
theorem Good97.small (hg : Good97 d C₀ P G) (hd : 1 < d)
    (hl : 10^36 ≤ log (d:ℝ)) (hsize : 4 ≤ c₃ choiceB*log d)
    (hv : P.v = D/log d) (hD : 1/c₃ choiceB ≤ D)
    (hp : Eligible97 d (log d) (2+4*C₀) p)
    {s : V → Option (Fin p)} {A : V → Finset (Option (Fin p))}
    (hs : Admissible G none A s) (ha : ∀ x ∉ Z, A x = univ)
    (ht : ((marked G none A Z (c₃ choiceB*log d) s).card:ℝ) ≤ Fintype.card V/200) :
    P.smallMeans G none A Z (c₃ choiceB*log d) s := by
  have hd₀ : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 < log (d:ℝ) := by linarith
  have hc : c₃ choiceB ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hroom := threshold97 (short_constant choice.1) hc hl hsize
    (exp_log hd₀).symm hp.1 hp.2.1 hp.2.2.1
  intro j hj
  have htri := triangle_charge hl (exp_log hd₀).symm (Nat.cast_nonneg _)
    hg.1.1.2.2 (P.minfrac j hj)
  refine controlled_low (hg.2.2 p hp j hj) htri (le_trans (by positivity) (P.minfrac j hj))
    (by linarith only [hsize]) (P.level_le97 hℓ hv hD j) rfl ?_ hs ha ht
  rw [Fintype.card_fin]
  exact hroom.2.1

end PaperB.Redraw93
#print axioms PaperB.Redraw93.triangle_charge
#print axioms PaperB.Redraw93.Good97.small
