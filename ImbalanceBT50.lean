module
public import ScalarBT50

@[expose] public section

/-! A simultaneous bound on directed counts between disjoint sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 ScopeH50 EnsembleY50 GraphY50 EdgesT50 UnionBD50
namespace ImbalanceBT50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {s t n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open TailBT50 ScalarBT50

def cuts (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  ∀ T S : Finset V, Disjoint T S →
    2*ℓ*S.card + Fintype.card V*ℓ*((d:ℝ)*S.card/Fintype.card V)^2 ≤ Fintype.card V →
    Rows63.count G T S ≤
    3*T.card + 6*(2*ℓ*S.card + Fintype.card V*ℓ*((d:ℝ)*S.card/Fintype.card V)^2)

def sizes (n d t : ℕ) (ℓ : ℝ) :=
  (Finset.range t).filter (fun s => fit n d s t ℓ)

variable (H : Data (Fintype.card V) d ℓ)
include H

lemma fixed (t : ℕ) :
    uniform d (fun G : Network V => ∃ s ∈ sizes (Fintype.card V) d t ℓ, bad s t G) ≤
      (t:ℝ)*(1/Fintype.card V)*(1/2)^t := by
  refine (UnionH50.union d _ (fun s => bad s t) (fun _ h => h)).trans ?_
  have he (s : ℕ) (hs : s ∈ sizes (Fintype.card V) d t ℓ) :
      uniform d (bad (V:=V) s t) ≤ (t:ℝ)/Fintype.card V*(1/4)^t := by
    have hf := (mem_filter.mp hs).2
    have hd : 12 ≤ d := by exact_mod_cast (show 12 ≤ (d:ℝ) by linarith [H.hl,H.high])
    have hm : 4*(3*t) ≤ Fintype.card V*d := by
      rw [← mul_assoc,mul_comm]
      exact Nat.mul_le_mul hf.2.2.2 hd
    exact (TailBT50.bound (Nat.cast_pos.mp H.hd) (TinyM50.order H) hf.1
      (numbers H hf).2 hm).trans (payment H hf)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((sizes (Fintype.card V) d t ℓ).card:ℝ) ≤ 2^t := by
    have hm : (sizes (Fintype.card V) d t ℓ).card ≤ t :=
      (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast hm.trans (Nat.lt_two_pow_self).le
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (t:ℝ)/Fintype.card V*(1/4)^t)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  ring_nf

theorem probability :
    uniform d (fun G : Network V => ¬cuts d ℓ G) ≤ 2/(Fintype.card V:ℝ) := by
  let E := Finset.range (Fintype.card V+1)
  refine (UnionH50.union d E (fun t G => ∃ s ∈ sizes (Fintype.card V) d t ℓ, bad s t G) ?_).trans ?_
  · intro G h
    unfold cuts at h
    push Not at h
    obtain ⟨T,S,hd,hb,hf⟩ := h
    have hp := H.hℓ
    have hs : 0 < S.card := by
      by_contra! hh
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)] at hf
      simp [Rows63.count] at hf
      linarith [Nat.cast_nonneg (α:=ℝ) T.card]
    let b := Fintype.card V*ℓ*((d:ℝ)*S.card/Fintype.card V)^2
    let a := 2*ℓ*S.card + b
    have h₃ : 0 ≤ b := by unfold b; positivity
    have ha : 1 ≤ a := by
      have hi : 1 ≤ (S.card:ℝ) := by exact_mod_cast hs
      unfold a
      linarith only [hi,h₃,mul_le_mul_of_nonneg_right H.hl (Nat.cast_nonneg (α:=ℝ) S.card)]
    let t := max T.card ⌈a⌉₊
    have ht : t ≤ Fintype.card V := max_le (card_le_univ _) (Nat.ceil_le.mpr hb)
    have ht' : a ≤ t := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have ht'' : (t:ℝ) ≤ T.card + 2*a := by
      rw [show t = max T.card ⌈a⌉₊ by rfl,Nat.cast_max]
      exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a),Nat.cast_nonneg (α:=ℝ) T.card])
    have hc : fit (Fintype.card V) d S.card t ℓ :=
      ⟨hs,(le_add_of_nonneg_right h₃).trans ht',(le_add_of_nonneg_left (by positivity)).trans ht',ht⟩
    obtain ⟨T',hT,_,he⟩ := exists_subsuperset_card_eq (subset_univ T)
      (show T.card ≤ t from le_max_left _ _) (by rwa [card_univ])
    refine ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),S.card,
      mem_filter.mpr ⟨mem_range.mpr (by have := (numbers H hc).1;omega),hc⟩,
      S,T',rfl,he,?_⟩
    have hu : candidates T S ⊆ candidates T' S := image_mono (fun e : V × V => key e.1 e.2) (product_subset_product hT (Subset.refl _))
    unfold HitI50.many
    apply le_trans _ (card_le_card (inter_subset_inter (Subset.refl _) hu))
    change 3*T.card + 6*a < Rows63.count G T S at hf
    exact_mod_cast (show 3*(t:ℝ) ≤ ((encode G ∩ candidates T S).card:ℝ) by
      linarith only [exact_count G hd,hf,ht''])
  exact (sum_le_sum (fun t _ => fixed H t)).trans
    ((GeometricM50.sum E _ (by positivity)).trans_eq (by ring))

end ImbalanceBT50
#print axioms ImbalanceBT50.probability
