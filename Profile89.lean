module
public import RowGraph89
public import Window89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [DecidableEq α] [Fintype α]

def exterior (c : V → α) (blank : α) := univ.filter fun x => c x = blank

def profile (c : V → α) (F Y : Finset V) (x : V) :=
  (c x, decide (x ∈ F), decide (x ∈ Y))

def required (c : V → α) (blank : α) (z : V) :=
  (univ.erase blank).erase (c z)

theorem deletion_room {Q m : ℕ} {b : ℝ} (hQ : 32 ≤ Q)
    (hb : 0 ≤ b) (hd : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*b) :
    ((Q:ℝ)-m)/Q ≤ 81/100*b := by
  have h : 100*((3*(Q+1)+3)/4) ≤ 81*Q := by omega
  have hr : 100*(((3*(Q+1)+3)/4 : ℕ):ℝ) ≤ 81*Q := by exact_mod_cast h
  apply (div_le_iff₀ (by positivity : 0 < (Q:ℝ))).mpr
  linarith only [hd, mul_le_mul_of_nonneg_right hr hb]

/-- Section 7, before conditioning. The alphabet has p active letters
and a single exterior marker. The flags F and Y may be arbitrary subsets
of the coloured vertices. Q=q-1 and m=p-1. -/
theorem profile_product [Nonempty V] (G : Network V) (d : ℕ) (c : V → α)
    (blank : α) (F Y : Finset V) (reg : ∀ z, (G.nb z).card = d)
    (spec : Centred45.residual G d)
    (hy : ∀ z ∈ Y, c z ≠ blank) (hf : ∀ z ∈ F, c z ≠ blank)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    {Q m : ℕ} (hp : Fintype.card α = m+2) (hr : m ≤ Q)
    (hQ : 32 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/1000)
    {ℓ C₀ : ℝ} (hl : 20 ≤ log ℓ) (hl0 : 0 < ℓ)
    (hdℓ : 8*ℓ ≤ d) (ha : ℓ/2 ≤ (d:ℝ)/Q) (ha' : (d:ℝ)/Q ≤ ℓ)
    (hb : fractionOf (exterior c blank) ≤ C₀/ℓ) (hc : 4*C₀ ≤ log ℓ)
    (hj : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank)) :
    let τ := profile c F Y
    let B := exterior c blank
    let h := log ℓ/2
    (∏ z ∈ Y, tiltedHit (labelMass G d τ c z) (flexMass G d τ c F z) d
      (required c blank z)) ≤ (p d Q)^Y.card *
      exp (-(17/100)*scaleD d Q*Y.card*fractionOf B - strength d Q h*Y.card*fractionOf F +
        scaleD d Q*cutError d Y B + strength d Q h*cutError d Y F) := by
  have h0 : 0 ≤ fractionOf (exterior c blank) := by unfold fractionOf; positivity
  have hroom := deletion_room hQ h0 hj
  obtain ⟨hh,hcut,hwin,hA⟩ := window_h hl hl0 hdℓ ha ha'
  have hsize := window_size_from_room (by positivity : 0 < (Q:ℝ))
    (Nat.cast_le.mpr hr) hl0 ha ha' h0 hb hc hroom
  refine graph_product G d (profile c F Y) c F Y (exterior c blank) (required c blank)
    reg spec ?_ ?_ ?_ ?_ hr (by omega) hd hA ht hh hcut hwin hsize hroom
  · intro z hz x he
    have h := congrArg (fun t => t.2.2) he
    simpa [profile,hz] using h
  · intro y h
    simp [exterior,hf y h]
  · intro z hz x he y hxy
    have hx : c x = c z := congrArg Prod.fst he
    have hc' : c y ≠ c z := (proper x (hx ▸ hy z hz) y hxy).trans_eq hx
    simp [required, exterior, hc']
  · intro z hz
    have hm : c z ∈ univ.erase blank := by simp [hy z hz]
    rw [required, card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, hp]
    omega

end PaperB.Penalty87
#print axioms PaperB.Penalty87.profile_product
#print axioms PaperB.Penalty87.deletion_room
