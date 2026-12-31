module
public import SignMean103

@[expose] public section

/-! A single spatial estimate applies at every background once the
activity parameter is the full jump scale. The lift records each
alternative with probability 1/max(u,arity-1), costing a factor two. -/
noncomputable section
open scoped Classical
open Real Finset PaperB
namespace HighSign106
set_option maxHeartbeats 1900000
variable {ℓ κ J₀ j₀ : ℝ}

lemma scale (hl : 1 ≤ ℓ) (hk : 10^48 ≤ κ) : 4 ≤ κ * ℓ := by
  have hk' : 0 ≤ κ := by linarith
  linarith only [hk, le_mul_of_one_le_right hk' hl]

lemma numbers (hl : 1 ≤ ℓ) (hk : 10^48 ≤ κ) :
    let L := 1 / (κ * ℓ)
    let p : ℝ := 1 / 10^14
    10 * L ≤ p^2 ∧
    p + 2304 * L^2 + 4*p + 2050*p + 0 ≤ 3000*p ∧
    4*p + 6*(p+152*L) + 16*(p+0)*L*1 ≤ 100*p ∧
    Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 10 L p := by
  intro L p
  have hℓ : 0 < ℓ := by linarith
  have hκ : 0 < κ := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hsmall : ℓ * L ≤ 1 / 10^48 := by
    unfold L
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hk hℓ.le]
  have hlow := (le_mul_of_one_le_left hL hl).trans hsmall
  have hsq := pow_le_pow_left₀ hL hlow 2
  refine ⟨?_,?_,?_,SignExplicit103.price hl hL hp ?_ ?_⟩
  · unfold p; linarith only [hlow]
  · unfold p; linarith only [hsq]
  · unfold p; linarith only [hlow]
  · unfold p; linarith only [hsmall]
  · unfold p; linarith only [hsmall]

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {U : Finset V} {σ : G.State C}
variable (f : Pins50.Space G U σ → ℝ) (hl : 1 ≤ ℓ) (hk : 10^48 ≤ κ)

theorem plan (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (i : C) (t : Pins50.Space G U σ)
    (hl : 1 ≤ ℓ) (hk : 10^48 ≤ κ) :
    SignVacant103.Plan f (κ*ℓ) (κ*ℓ) i t ℓ 140000 J₀ j₀
      (3000*(1/10^14)) (100*(1/10^14)) 0 0 := by
  obtain ⟨h₁,h₂,h₃,hp⟩ := numbers hl hk
  have hb : 0 < κ*ℓ := by linarith only [scale hl hk]
  have hE := Smooth68.enn f (κ*ℓ) (κ*ℓ) i t hb
  have hD := Smooth68.dnn f (κ*ℓ) (κ*ℓ) i t hb hw
  have hF := Smooth68.dnn f (κ*ℓ) (κ*ℓ) i t hb (w:=Lift52.Flat V) (fun _ _ => zero_le_one)
  refine ⟨1/10^14,1,1/10^14,0,0,0,fun _ => False,
    by norm_num,by norm_num,h₁,le_rfl,by norm_num,le_rfl,
    ⟨hE,hD,hF⟩,h₂,h₃,le_rfl,?_,?_,Or.inl hp⟩
  · simp only [mul_zero,zero_mul,zero_add,le_refl]
  · rw [add_zero]; exact hp

end HighSign106
#print axioms HighSign106.scale
#print axioms HighSign106.numbers
#print axioms HighSign106.plan
