module
public import GridK50

@[expose] public section

/-! The regular-graph estimate with explicit parameter choices.
The schedule is now a conclusion. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50 ConstantsK50 InputsK50
namespace PaperB.Network
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
  {ℓ p₀ s c : ℝ} {m M J k₀ d N : ℕ}

section
variable (D : Off (Fintype.card V) (Fintype.card C) M k₀ p₀ ℓ s c)
  (hℓ : exp ℓ = (d:ℝ))
include D hℓ

omit [Nonempty V] in
lemma admissible_degree : 16 ≤ d ∧ d < Fintype.card V := by
  have h := (div_lt_one D.hn).mp (DensityK50.small D)
  have ht := D.d_large
  rw [hℓ] at ht h
  exact ⟨by exact_mod_cast (show (16:ℝ) ≤ d by linarith),Nat.cast_lt.mp h⟩

lemma short_grid (g : GridD50.params ℓ (B s c) (level s c ℓ) N) :
    ((N:ℝ)+2)/(d:ℝ)^(2*Fintype.card V) ≤ 1/(d:ℝ)^Fintype.card V := by
  have hd : 1 ≤ (d:ℝ) := by linarith [D.d_large]
  have he : (N:ℝ)+1 ≤ r N := by unfold r; exact_mod_cast Nat.lt_two_pow_self
  have ht := g.schedule.narrow (le_refl N)
  have hn := le_self_pow₀ hd (Fintype.card_pos (α:=V)).ne'
  have hp : (N:ℝ)+2 ≤ (d:ℝ)^Fintype.card V := by
    linarith only [he,ht,hℓ,hn,Real.add_one_le_exp ℓ]
  have h0 : 0 < (d:ℝ) := by linarith
  rw [two_mul,pow_add]
  field_simp
  exact hp

theorem off_band_exposure (hm : Even (Fintype.card V*d)) :
    ∃ N, GridD50.params ℓ (B s c) (level s c ℓ) N ∧ (r N)^2 ≤ 4*ℓ ∧
    EnsembleY50.uniform d (fun G : Network V =>
      RandomR50.failure G C M k₀ (level s c ℓ) N (exp ℓ) p₀ ℓ (B s c)) ≤
      1/(d:ℝ)^Fintype.card V := by
  obtain ⟨N,g,h,L⟩ := GridK50.choose D
  obtain ⟨hd,hn⟩ := admissible_degree D hℓ
  refine ⟨N,g,h,le_trans ?_ (short_grid D hℓ g)⟩
  rw [hℓ] at L ⊢
  exact regular_exposure hd hn hm L

end

variable [Nonempty C]

theorem off_band_mixing
    (D : Off (Fintype.card V) (Fintype.card C) (2*m*(J-1)) k₀ p₀ ℓ s c)
    (hℓ : exp ℓ = (d:ℝ)) (hm : Even (Fintype.card V*d)) :
    ∃ N, GridD50.params ℓ (B s c) (level s c ℓ) N ∧ (r N)^2 ≤ 4*ℓ ∧
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.implication C p₀ ℓ (B s c) m J k₀ (level s c ℓ) N) ≤
      1/(d:ℝ)^Fintype.card V := by
  obtain ⟨N,g,h,L⟩ := GridK50.choose D
  obtain ⟨hd,hn⟩ := admissible_degree D hℓ
  exact ⟨N,g,h,(regular_mixing hd hn hm hℓ L).trans (short_grid D hℓ g)⟩

end PaperB.Network
#print axioms PaperB.Network.off_band_exposure
#print axioms PaperB.Network.off_band_mixing
