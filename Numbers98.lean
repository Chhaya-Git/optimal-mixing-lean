module
public import Peel97

@[expose] public section

namespace PaperB.Clear97
open Real

/-- Use k candidate colours, discard the h most frequent names and
allow at most cap original blockers per candidate. -/
theorem numbers98 {d ℓ c : ℝ} {p : ℕ}
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hp : 0 < p) (hload : d/p ≤ 2*ℓ)
    (hc : 0 < c) (hc' : c ≤ 1) (hsize : 4096 ≤ c*ℓ) :
    ∃ k h cap : ℕ, c*ℓ/8 ≤ (k:ℝ) ∧ (k:ℝ)+2 ≤ c*ℓ ∧
      d ≤ ((h*cap:ℕ):ℝ) ∧ (k:ℝ)+h+(p:ℝ)/2+2+ℓ ≤ (p:ℝ) ∧
      ((k*cap:ℕ):ℝ) ≤ 33*ℓ^2 := by
  let k := ⌊c*ℓ/4⌋₊
  let h := p/8
  let cap := ⌈32*ℓ⌉₊
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hcℓ := mul_le_of_le_one_left hl₀.le hc'
  have hk : (k:ℝ) ≤ c*ℓ/4 := Nat.floor_le (by positivity)
  have hk' : c*ℓ/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hd₁ := (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mp hload
  have hd₂ : 10^6*ℓ^2 ≤ d := by rw [hd]; exact MarginU50.power hl (by decide)
  have hp₁ : 100*ℓ ≤ (p:ℝ) := by
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hd₁,hd₂,sq_nonneg ℓ]
  have hp₂ : 16 ≤ p := by
    have h16 : (16:ℝ) ≤ p := by linarith only [hl,hp₁]
    exact_mod_cast h16
  have hh : (p:ℝ) ≤ 16*h := by
    exact_mod_cast (show p ≤ 16*h by unfold h; omega)
  have hh' : 8*(h:ℝ) ≤ p := by
    exact_mod_cast (show 8*h ≤ p by unfold h; omega)
  have hc₁ : 32*ℓ ≤ cap := Nat.le_ceil _
  have hc₂ : (cap:ℝ) < 32*ℓ+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k,h,cap,by linarith only [hk',hsize],by linarith only [hk,hsize],
    ?_,by linarith only [hk,hcℓ,hh',hp₁,hl],?_⟩
  · rw [Nat.cast_mul]
    linarith only [hd₁, mul_le_mul_of_nonneg_left hh hl₀.le,
      mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α:=ℝ) h)]
  · rw [Nat.cast_mul]
    have h₁ : (k:ℝ) ≤ ℓ := by linarith only [hk,hcℓ,hl₀]
    have h₂ : (cap:ℝ) ≤ 33*ℓ := by linarith only [hc₂,hl]
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) hl₀.le).trans_eq (by ring)

/-- The two generations of blockers reached from the serial remainder
and the single generation from the other short sites fit in n/d. -/
theorem allowance98 {d ℓ n a r B : ℝ} (hd : 0 < d) (hl : 10^36 ≤ ℓ)
    (hn : 0 ≤ n) (ha : a ≤ n/(d*ℓ^4)) (hr : r ≤ 6400*n/(d*ℓ^14))
    (hb : 0 ≤ B) (hb' : B ≤ 33*ℓ^2) :
    B*a+(1+B)^2*r ≤ n/d := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hb₂ : 1+B ≤ 34*ℓ^2 := by linarith only [hb',one_le_pow₀ hl₁ (n:=2)]
  have h₁ : 33/ℓ^2 ≤ 1/2 := by
    field_simp
    linarith only [hl,le_self_pow₀ hl₁ (by decide : 2 ≠ 0)]
  have h₂ : 34^2*6400/ℓ^10 ≤ 1/2 := by
    field_simp
    linarith only [hl,le_self_pow₀ hl₁ (by decide : 10 ≠ 0)]
  calc
    _ ≤ B*(n/(d*ℓ^4))+(1+B)^2*(6400*n/(d*ℓ^14)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hb)
        (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
    _ ≤ 33*ℓ^2*(n/(d*ℓ^4))+(34*ℓ^2)^2*(6400*n/(d*ℓ^14)) := by gcongr
    _ = (33/ℓ^2 + 34^2*6400/ℓ^10)*(n/d) := by field_simp
    _ ≤ n/d := mul_le_of_le_one_left (by positivity) (by linarith only [h₁,h₂])

end PaperB.Clear97
#print axioms PaperB.Clear97.numbers98
#print axioms PaperB.Clear97.allowance98
