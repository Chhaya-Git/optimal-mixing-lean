module
public import OffBF50

@[expose] public section

/-! A prescribed balanced vertex colouring survives under a uniform pairing with the expected first-moment exponent. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace FirstBF50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ}

open SlotsBF50 OffBF50

def ratio (k : ℕ) := 1-1/(k:ℝ)

lemma pos (hk : 2 ≤ k) : 0 < ratio k := by
  have h : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (k:ℝ))).mpr (by linarith))

lemma identity (I : Type*) [Fintype I] (hk : 2 ≤ Fintype.card I) :
    ratio (Fintype.card I)*(Fintype.card I:ℝ)^2 = Fintype.card (Labels I) := by
  have hp : 0 < Fintype.card I := by omega
  rw [labels,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,ratio]
  field_simp

lemma injection (g : V → I) (ht : ∀ i, freq g i*d = 2*(Fintype.card I-1)*t) :
    (slice (Fin m) (fun _ : Labels I => t)).card ≤
      ((slice (Slots m) (fun i => freq g i*d)).filter (allowed (· ≠ ·))).card := by
  refine card_le_card_of_injOn send ?_ injective.injOn
  intro w hw
  refine mem_filter.mpr ⟨HistBE50.mem.mpr (funext fun i => ?_),proper _⟩
  exact (balanced w (HistBE50.mem.mp hw) i).trans (ht i).symm

theorem lower (g : V → I) (h : Fintype.card V*d = 2*m)
    (hm : 0 < m) (hk : 2 ≤ Fintype.card I)
    (he : Fintype.card I*(Fintype.card I-1)*t = m)
    (ht : ∀ i, freq g i*d = 2*(Fintype.card I-1)*t) :
    exp (-price (Labels I) m) * ratio (Fintype.card I)^m ≤
      prob (d:=d) (m:=m) (succeeds (· ≠ ·) g) := by
  have hv : 0 < (slice (Slots m) (fun i => freq g i*d)).card := by
    let e := Fintype.equivOfCardEq (size h)
    exact card_pos.mpr ⟨g ∘ source e,HistBE50.mem.mpr (law e g)⟩
  have hc : ((slice (Slots m) (fun i => freq g i*d)).card:ℝ) ≤ (Fintype.card I:ℝ)^(2*m) := by
    have h := card_le_univ (slice (Slots m) (fun i => freq g i*d))
    rw [Fintype.card_fun,slots] at h
    exact_mod_cast h
  have hs := SampleBE50.balanced (Fin m) (Labels I) t (by simpa using hm)
    (by rw [labels,Fintype.card_fin,he])
  rw [Fintype.card_fin] at hs
  rw [project _ _ h,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (exp_pos _).le
    (pow_nonneg (pos hk).le m))).trans ?_
  refine le_trans ?_ (hs.trans (Nat.cast_le.mpr (injection g ht)))
  rw [mul_assoc,pow_mul,← mul_pow,identity I hk]

end FirstBF50
#print axioms FirstBF50.lower
