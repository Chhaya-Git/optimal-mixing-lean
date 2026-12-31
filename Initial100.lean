module
public import Pin100
public import Pull100

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}


/-- The unmarked small-cutoff estimate after any admissible sequence
of bans. It holds for every W, even when its pins are not closed. -/
theorem ordinary100 (hg : ready99 d G) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hq : eligible d (log d) q) (W : Finset V) (x : V) (i : G.State (Fin q))
    (Y : Finset V) (hY : Y ⊆ G.nb x \ W)
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    ApplyD50.ordinary (Free45.cut G (W.erase x)) (Free45.lists G W x i Y)
      (cutoff100 (log d)) := by
  have H := hg.2.2.2.2.1
  refine pull100 G W x i Y hY _ ?_ (masked100 hg hn hbig hq W x i Y hY hw)
  apply Nat.ceil_le.mpr
  exact (window choice.1 H.hℓ hbig).2.2.2.1.trans (compare99 H hq).1

/-- The price of freezing a source in addition to the original pins. -/
theorem extra100 {n : ℕ} (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6 ≤ n) :
    (n:ℝ)/200 + ⌊(n:ℝ)/(2*(d:ℝ)*ℓ^10)⌋₊ + 1 ≤ (n:ℝ)/190 := by
  have h₁ : (10000:ℝ) ≤ 2*(d:ℝ)*ℓ^10 := by
    have hh : 1 ≤ ℓ^10 := one_le_pow₀ (by linarith only [H.hl])
    linarith only [le_mul_of_one_le_right H.hd.le hh,H.high,H.min]
  have hf : (↑⌊(n:ℝ)/(2*(d:ℝ)*ℓ^10)⌋₊:ℝ) ≤ (n:ℝ)/10000 :=
    (Nat.floor_le (by have := H.hd; positivity)).trans
      (div_le_div_of_nonneg_left H.hn.le (by norm_num) h₁)
  linarith only [H.high,H.min,hn,le_self_pow₀ (by linarith only [H.hl,H.high] : 1 ≤ (d:ℝ))
    (by decide : 6 ≠ 0),hf]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.ordinary100
#print axioms PaperB.Redraw93.extra100
