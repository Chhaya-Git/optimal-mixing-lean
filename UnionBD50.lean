module
public import Pathgraph50Replay

@[expose] public section

/-! If the incidence test fails on a regular graph, a small edge set certifies the failure. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50 ScopeH50 GraphY50 EdgesT50
namespace UnionBD50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B S T X : Finset V}
  {d n j s t : ℕ} {ℓ p a b u : ℝ}

def candidates (S T : Finset V) : Links V :=
  (S ×ˢ T).image (fun e => key e.1 e.2)

lemma size (S T : Finset V) : (candidates S T).card ≤ S.card*T.card :=
  card_image_le.trans (card_product S T).le

lemma incidence (G : Network V) (S T : Finset V) :
    Rows63.count G S T ≤ 2*((encode G ∩ candidates S T).card:ℝ) := by
  have h : ∑ x ∈ S, (G.nb x ∩ T).card ≤ 2*(encode G ∩ candidates S T).card := by
    rw [← DegreeY50.handshake (inter_subset_left.trans (encode_sub G))]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ S))
    intro x hx
    apply card_le_card
    intro y hy
    rw [edge_valid (inter_subset_left.trans (encode_sub G))]
    refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨(x,y),
      mem_product.mpr ⟨hx,(mem_inter.mp hy).2⟩,rfl⟩⟩
    rw [← edge_valid (encode_sub G),decode]
    exact (mem_inter.mp hy).1
  unfold Rows63.count
  exact_mod_cast h

omit [Fintype V] in
lemma maximum (hr : ∀ x, (G.nb x).card = d) (S T : Finset V) :
    Rows63.count G S T ≤ d*(T.card:ℝ) := by
  rw [Rows63.symmetry,Rows63.count,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => Nat.cast_le.mpr ?_
  exact (card_le_card inter_subset_left).trans_eq (hr x)

def event (u : ℝ) (s j : ℕ) (G : Network V) :=
  ∃ S T : Finset V, S.card = s ∧ T ⊆ S ∧ (T.card:ℝ) ≤ (Fintype.card V:ℝ)*u ∧
    HitI50.many (candidates S T) (j*s) G

def sizes (n d j : ℕ) :=
  (Finset.range (n+1)).filter fun s => 0 < s ∧ 4*(j*s) ≤ n*d

theorem failure (hr : ∀ x, (G.nb x).card = d) (hu : 4*u ≤ 1)
    (h : ¬Stable65.few G ((Fintype.card V:ℝ)*u) (4*j)) :
    ∃ s ∈ sizes (Fintype.card V) d j, event u s j G := by
  unfold Stable65.few at h
  push Not at h
  obtain ⟨X,hX,S,hS⟩ := h
  have ht : ((S ∩ X).card:ℝ) ≤ (Fintype.card V:ℝ)*u :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hX
  have hp : 0 < S.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at hS
    simp [Rows63.count] at hS
  have he : 4*(j*S.card) ≤ Fintype.card V*d := by
    have he : 4*((j:ℝ)*S.card) ≤ (Fintype.card V:ℝ)*d := by
      linarith only [hS,maximum hr S (S ∩ X),mul_le_mul_of_nonneg_left ht
        (Nat.cast_nonneg (α:=ℝ) d), mul_le_mul_of_nonneg_left hu
        (by positivity : 0 ≤ (Fintype.card V:ℝ)*d),
        show (0:ℝ) ≤ (Fintype.card V:ℝ)*d by positivity]
    exact_mod_cast he
  refine ⟨S.card,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),hp,he⟩,
    S,S ∩ X,rfl,inter_subset_left,ht,?_⟩
  unfold HitI50.many
  have he : (j:ℝ)*S.card ≤ ((encode G ∩ candidates S (S ∩ X)).card:ℝ) := by
    linarith only [incidence G S (S ∩ X),hS]
  exact_mod_cast he

end UnionBD50
#print axioms UnionBD50.failure
