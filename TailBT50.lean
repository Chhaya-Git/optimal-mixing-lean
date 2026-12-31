module
public import Levels50Replay

@[expose] public section

/-! Witnesses for disjoint pairs with many edges. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 ScopeH50 EnsembleY50 GraphY50 EdgesT50 UnionBD50
namespace TailBT50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {s t n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

def bad (s t : ℕ) (G : Network V) :=
  ∃ S T : Finset V, S.card = s ∧ T.card = t ∧ HitI50.many (candidates T S) (3*t) G

lemma exact_count (G : Network V) (hd : Disjoint T S) :
    Rows63.count G T S ≤ ((encode G ∩ candidates T S).card:ℝ) := by
  have h : ∑ x ∈ T, (G.nb x ∩ S).card ≤ (encode G ∩ candidates T S).card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun e : Σ _ : V,V => key e.1 e.2) ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_sigma.mp h
      refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨(x,y),
        mem_product.mpr ⟨hx,(mem_inter.mp hy).2⟩,rfl⟩⟩
      rw [← edge_valid (encode_sub G),decode]
      exact (mem_inter.mp hy).1
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
    rcases DegreeY50.same_key.mp (show key x y = key u v from h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact (disjoint_left.mp hd (mem_sigma.mp hxy).1 (mem_inter.mp (mem_sigma.mp huv).2).2).elim
  unfold Rows63.count
  exact_mod_cast h

def price (n k : ℕ) := (exp 1*n/k)^k

lemma choose (hn : 0 < Fintype.card V) (hs : 0 < s) :
    (((univ : Finset V).powersetCard s).card:ℝ) ≤ price (Fintype.card V) s := by
  rw [card_powersetCard,card_univ,price,mul_div_assoc]
  exact BinomialI50.choose _ (by positivity) (by field_simp;exact le_rfl)

theorem bound (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hs : 0 < s) (ht : 0 < t) (hm : 4*(3*t) ≤ Fintype.card V*d) :
    uniform d (bad (V:=V) s t) ≤
      price (Fintype.card V) s * price (Fintype.card V) t *
        (4*exp 1*d*((s:ℝ)/Fintype.card V)/3)^(3*t) := by
  let E := (univ : Finset V).powersetCard s ×ˢ (univ : Finset V).powersetCard t
  have hv : 0 < Fintype.card V := by omega
  refine (UnionH50.union d E (fun e => HitI50.many (candidates e.2 e.1) (3*t)) ?_).trans ?_
  · rintro G ⟨S,T,hS,hT,h⟩
    exact ⟨(S,T),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hS⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩,h⟩
  have he (e : Finset V × Finset V) (he : e ∈ E) :
      uniform d (HitI50.many (candidates e.2 e.1) (3*t)) ≤
        (4*exp 1*d*((s:ℝ)/Fintype.card V)/3)^(3*t) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp he
    have hs' := (mem_powersetCard.mp h₁).2
    have ht' := (mem_powersetCard.mp h₂).2
    simpa only [Nat.cast_ofNat] using PriceBD50.single hd (by decide : 0 < 3) hn hm e.2 e.1 ht'
      (by positivity : 0 < (s:ℝ)/Fintype.card V) (by rw [hs',mul_div_cancel₀ _ (by positivity)])
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (choose hv hs) (choose hv ht)
    (by positivity) (by unfold price;positivity)) (by positivity)

end TailBT50
#print axioms TailBT50.bound
