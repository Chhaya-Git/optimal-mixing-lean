module
public import Sequence98
public import BatchPath98
public import BatchOrder98
public import BatchSupply98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable [Fintype V] [Nonempty V] {p : ℕ}

/-- Everything after the first two rounds of the batch proof. Their
hypothesis has to hold again after each successful batch. -/
theorem batch98 (hr : ∀ x, (G.nb x).card = d)
    (hc : Centred45.residual G d) (ht : SparseM50.small 4 (1/(d:ℝ)^3) G)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : (d:ℝ)^6 ≤ Fintype.card V)
    (hp : (d:ℝ)/(4*ℓ) ≤ (p:ℝ))
    (s : V → Option (Fin p)) (A : V → Finset (Option (Fin p))) (b : Option (Fin p))
    (hs : Admissible G none A s) (hlive : ∀ x ∈ S, s x ≠ none)
    (ha : ∀ x ∈ S, A x = univ)
    (hout : ∀ x ∈ S, (((G.nb x \ S).image s).card:ℝ) ≤ 1+ℓ)
    (he : ∀ t, Reach G none A s t → (∀ x ∉ S, t x = s x) →
      early98 G none b A t S ℓ) :
    ∃ v, Reach G none A s v ∧ (∀ x ∈ S, v x ≠ b) ∧ (∀ x ∉ S, v x = s x) := by
  have hd₁ : 1 ≤ (d:ℝ) := by
    rw [hd]
    exact one_le_exp (by linarith only [hl])
  have hk := batch_floor98 (zero_lt_one.trans_le hd₁) hn
  apply batch_progress98 G none b A s S hk.1
  intro t hreach hoff J hJ _ hj
  obtain ⟨E,D,hE,hD,hsize,h₁,h₂⟩ := he t hreach hoff
  have hout' (x : V) (hx : x ∈ S) : (((G.nb x \ S).image t).card:ℝ) ≤ 1+ℓ := by
    have heq : (G.nb x \ S).image t = (G.nb x \ S).image s :=
      image_congr fun y hy => hoff y (mem_sdiff.mp hy).2
    rw [heq]
    exact hout x hx
  obtain ⟨B,hB,hsupply⟩ := batch_supply98 hr hd hl hp t A b (hD.trans hE) ha hout'
  have hrem := rounds98_ten hc hd hl hp D hsize
  have hserial := serial98 ht hd₁ (batch_p98 hd hl hp) hrem
  obtain ⟨L,r,rank,hg,hb,hser,hrest,hdown,hlate⟩ := batch_order98
    (seq98 G p S E D) rfl (seq98_nested hE hD) (seq98_first h₁ h₂) seq98_later hsupply hserial
  have hR : rounds98 G p D 10 ⊆ S :=
    (rounds98_nested (by decide : 0 ≤ 10)).trans (hD.trans hE)
  exact batch_path98 hr hd hl ht hB (hJ.trans (filter_subset _ _)) hR
    ((Nat.cast_le.mpr hj).trans hk.2) hrem (hreach.valid hs)
    (fun x hx => mt (hreach.blank_eq x).mp (hlive x hx))
    L r rank hg hb hser hrest hdown hlate

end PaperB.Clear97
#print axioms PaperB.Clear97.batch98
