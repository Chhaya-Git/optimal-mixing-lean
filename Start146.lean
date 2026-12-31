module
public import Regular146
public import Union146

@[expose] public section

/-! Uniform initialisation guarantee, including every legal deletion order, without a supplied colouring. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open EnsembleY50 Results110
variable {n d q : ℕ} {G : Network (Fin n)}

def starts146 (d : ℕ) (G : Network (Fin n)) :=
  let ℓ := log (d:ℝ)
  let b := 4*⌈(exp (ℓ/4))^3⌉₊
  ∀ q, test146 d q ℓ →
    let k := q-b
    k+b = q ∧ Nonempty (G.State (Fin q)) ∧
      ∀ xs, Prefix146 G b (skipped146 G k) xs →
        ∃ ys c, Fill146 G b (skipped146 G k) (xs ++ ys) c ∧ G.proper (combine146 G k c)

theorem initialise146 (hd : 16 ≤ d) (hl : 10^36 ≤ log (d:ℝ)) (hn : (d:ℝ)^6 ≤ n)
    (hs : Centred45.residual G d) (hf : few146 d n (log d) G) : starts146 d G := by
  unfold starts146
  intro ℓ b q hq k
  have he : (d:ℝ) = exp ℓ := (exp_log (Nat.cast_pos.mpr (by omega : 0 < d))).symm
  have hb : 0 < b := by unfold b; positivity
  have hq' : k+b=q := Nat.sub_add_cancel (reserve146 (k:=k) he hl hq.1 hq.2.2 rfl).2.1
  have hx : skipped146 G k = skipped145 G k := by
    ext v
    simp [skipped146,skipped145]
  have hw := hf q hq
  change (skipped145 G k).card < 2*⌈(n:ℝ)/exp (ℓ/4)⌉₊ at hw
  rw [←hx] at hw
  have hg := spectral146 he hl hn hs hw
  have hu := state146 hb hg
  rw [hq'] at hu
  exact ⟨hq',hu,fun _ hp => hp.success hb hg⟩

theorem start_bound146 (hd : 16 ≤ d) (hl : 10^36 ≤ log (d:ℝ))
    (hm : Even (n*d)) (hn : (d:ℝ)^6 ≤ n) :
    1 - 9*(d:ℝ)^3/n ≤ uniform d (fun G : Network (Fin n) => starts146 d G) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have he := (exp_log (zero_lt_one.trans_le hd')).symm
  have ha := regular_bound146 hd hl hm hn
  have hb := union146 he hl hn hm
  have hc := UnionH50.two (Q:=fun G : Network (Fin n) => Centred45.residual G d)
    (A:=fun G => starts146 d G) (B:=fun G => ¬few146 d n (log d) G) d
    (fun G hG => or_iff_not_imp_right.mpr (fun h' => initialise146 hd hl hn hG (not_not.mp h')))
  have hh : (d:ℝ)/n ≤ (d:ℝ)^3/n :=
    div_le_div_of_nonneg_right (le_self_pow₀ hd' (by decide)) (by positivity)
  rw [mul_div_assoc] at ha ⊢
  linarith only [ha,hb,hc,hh]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.initialise146
#print axioms PaperB.Overlap107.start_bound146
