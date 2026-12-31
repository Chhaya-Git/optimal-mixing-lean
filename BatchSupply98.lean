module
public import Install98
public import Rounds98

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real

private theorem batch_big98 {d p ℓ : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hp : d/(4*ℓ) ≤ p) : 100*ℓ ≤ p := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hd₂ : 10^6*ℓ^2 ≤ d := by rw [hd]; exact MarginU50.power hl (by decide)
  apply le_trans _ hp
  rw [le_div_iff₀ (by positivity)]
  linarith only [hd₂,sq_nonneg ℓ]

theorem batch_p98 {d p ℓ : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hp : d/(4*ℓ) ≤ p) : 6 ≤ p := by
  linarith only [batch_big98 hd hl hp,hl]

/-- After the first two rounds, four candidates can be chosen with
at most four times 65ℓ original blockers in total. -/
theorem batch_supply98 {V : Type*} {G : Network V} {d p : ℕ} {ℓ : ℝ}
    {S D : Finset V} (hr : ∀ x, (G.nb x).card = d)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hp : (d:ℝ)/(4*ℓ) ≤ (p:ℝ)) (s : V → Option (Fin p))
    (A : V → Finset (Option (Fin p))) (b : Option (Fin p))
    (hDS : D ⊆ S) (ha : ∀ x ∈ S, A x = univ)
    (hout : ∀ x ∈ S, (((G.nb x \ S).image s).card:ℝ) ≤ 1+ℓ) :
    ∃ B : ℕ, (B:ℝ) ≤ 4*65*ℓ ∧ supply G none b A s S D 4 B p := by
  let h := p/8
  let cap := ⌈64*ℓ⌉₊
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hp₁ := batch_big98 hd hl hp
  have hp₂ : 16 ≤ p := by
    have h16 : (16:ℝ) ≤ p := by linarith only [hl,hp₁]
    exact_mod_cast h16
  have hh : (p:ℝ) ≤ 16*h := by
    exact_mod_cast (show p ≤ 16*h by unfold h; omega)
  have hh' : 8*(h:ℝ) ≤ p := by
    exact_mod_cast (show 8*h ≤ p by unfold h; omega)
  have hc₁ : 64*ℓ ≤ cap := Nat.le_ceil _
  have hc₂ : (cap:ℝ) < 64*ℓ+1 := Nat.ceil_lt_add_one (by positivity)
  have hdeg (x : V) (_ : x ∈ D) : (G.nb x).card ≤ h*cap := by
    rw [hr]
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    linarith only [(div_le_iff₀ (by positivity : 0 < 4*ℓ)).mp hp,
      mul_le_mul_of_nonneg_left hh hl₀.le,
      mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α:=ℝ) h)]
  have hroom : ((4:ℕ):ℝ)+h+(p:ℝ)/2+2+ℓ ≤ p := by
    norm_num
    linarith only [hh',hp₁,hl]
  refine ⟨4*cap,?_,supply_of_pool hdeg (option_pool98 G b A s S D hDS ha
    (fun x hx => hout x (hDS hx)) hroom)⟩
  rw [Nat.cast_mul]
  norm_num
  linarith only [hc₂,hl]

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_p98
#print axioms PaperB.Clear97.batch_supply98
