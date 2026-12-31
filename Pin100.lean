module
public import Full100
public import Bans100

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}


variable {n : ℕ}

/-- Pay the small component error using exactly the manuscript size
condition. -/
theorem error100 (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6*ℓ ≤ n) :
    6404*(d:ℝ)^5*ℓ^2/n ≤ 1/1024 := by
  have h₁ : 1000*ℓ ≤ ℓ^4 := by
    have hh := mul_le_mul_of_nonneg_right H.hl H.hℓ.le
    linarith only [hh,pow_le_pow_right₀ (by linarith only [H.hl] : 1 ≤ ℓ) (by decide : 2 ≤ 4)]
  have h₂ : 6404*1024*ℓ ≤ (d:ℝ) := by
    linarith only [h₁,H.large,H.hℓ]
  rw [div_le_iff₀ H.hn]
  linarith only [hn,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (pow_nonneg H.hd.le 5) H.hℓ.le)]

theorem pins100 (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6 ≤ n) :
    (d:ℝ) ≤ n/(2*(d:ℝ)*ℓ^10) := by
  have hh := MarginU50.power H.min (by decide : 10 ≤ 100)
  rw [H.log] at hh
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.high,H.hl]
  rw [le_div_iff₀ (by have := H.hℓ; positivity)]
  linarith only [hn,mul_le_mul_of_nonneg_left hh (sq_nonneg (d:ℝ)),
    pow_le_pow_right₀ hd (by decide : 3 ≤ 6), pow_nonneg H.hd.le 3]

/-- Includes the original pins and any subset of the banned neighbours. -/
theorem masked100 (hg : ready99 d G) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hq : eligible d (log d) q) (W : Finset V) (x : V) (i : G.State (Fin q))
    (Y : Finset V) (hY : Y ⊆ G.nb x \ W)
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    let A := masks100 W x i.val Y
    mass (fun t : Whole100 G A => bad100 G A (cutoff100 (log d)) t.val) ≤
      1/1024 * Fintype.card (Whole100 G A) := by
  intro A
  have H := hg.2.2.2.2.1
  have hy : Y.card ≤ d :=
    (card_le_card (hY.trans sdiff_subset)).trans (hg.2.2.2.1 x).le
  have hy' := (Nat.cast_le (α:=ℝ) |>.mpr hy).trans (pins100 H hg.2.2.2.2.2)
  have hz : (((W.erase x ∪ Y).card):ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10) := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact (add_le_add hw hy').trans_eq (by
      have := H.hd
      have := H.hℓ
      field_simp
      ring)
  refine (full100 (component100 hg hn hbig) H.hℓ hq A hz ?_).trans
    (mul_le_mul_of_nonneg_right (error100 H hn) (Nat.cast_nonneg _))
  intro v hv
  have h := not_or.mp (mt mem_union.mpr hv)
  simp [A,masks100,h.1,h.2]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.error100
#print axioms PaperB.Redraw93.pins100
#print axioms PaperB.Redraw93.masked100
