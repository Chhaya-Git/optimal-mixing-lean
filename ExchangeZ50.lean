module
public import ActionsZ50

@[expose] public section

/-! A uniform lower bound on the conditional probability of an
edge, even after the other edges of the small set are penalised. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ExchangeZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open TicketZ50 CompareZ50

def partition (V : Type*) [Fintype V] (d : ℕ) (f : V × V → ℝ) :=
  ∑ D ∈ regular V d, weight f D

def hit (V : Type*) [Fintype V] (d : ℕ) (f : V × V → ℝ) (e : V × V) :=
  ∑ D ∈ regular V d with e ∈ D, weight f D

def miss (V : Type*) [Fintype V] (d : ℕ) (f : V × V → ℝ) (e : V × V) :=
  ∑ D ∈ regular V d with e ∉ D, weight f D

def rate (n d u : ℕ) :=
  (tickets n d u:ℝ) / ((tickets n d u:ℝ) + ((n*d:ℕ)^2:ℕ))

variable {f : V × V → ℝ} {e : V × V}

lemma total {d : ℕ} (hD : D ∈ regular V d) : ∀ y, ((graphOf D).nb y).card = d :=
  fun y => congrFun (SliceY50.mem.mp hD).2 y

lemma nonneg (hf : supported T f) (D : Links V) : 0 ≤ weight f D :=
  prod_nonneg fun e _ => (hf.1 e).1

lemma switch (hf : supported T f) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (he : f (key a b) = 1) (d : ℕ) :
    (tickets (Fintype.card V) d T.card:ℝ) * miss V d f (key a b) ≤
      (((Fintype.card V*d:ℕ)^2:ℕ):ℝ)*hit V d f (key a b) := by
  refine ActionsZ50.compare (nonneg hf) _ _
    (F:=fun D => forward (graphOf D) T a b)
    (J:=fun D => reverse (graphOf D))
    (fun D hD => fwd (total (mem_filter.mp hD).1) _ _ _)
    (fun D hD => rev (total (mem_filter.mp hD).1))
    (fun D => TripleZ50.change D a b) (fun D => undo D a b) ?_
  rintro D hD ⟨⟨x,y⟩,⟨z,w⟩⟩ h
  obtain ⟨hr,hm⟩ := mem_filter.mp hD
  have hu := (SliceY50.mem.mp hr).1
  have hr' := ReadyZ50.ready ha hb hab hu hm h
  exact ⟨mem_filter.mpr ⟨TripleZ50.regular hr' hr,by simp [TripleZ50.change,ReadyZ50.tri]⟩,
    ticket hr' hu,inverse hr',compare hr' hf he⟩

lemma split (d : ℕ) (e : V × V) (f : V × V → ℝ) :
    hit V d f e + miss V d f e = partition V d f :=
  sum_filter_add_sum_filter_not (regular V d) (fun D => e ∈ D) (weight f)

theorem charge (hf : supported T f) (he : e ∈ keys T) (h : f e = 1)
    (hn : 0 < Fintype.card V) (hd : 0 < d) :
    rate (Fintype.card V) d T.card * partition V d f ≤ hit V d f e := by
  obtain ⟨⟨a,b⟩,hi,rfl⟩ := mem_image.mp he
  obtain ⟨hu,hab⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  have ht := switch hf ha hb hab h d
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← split d (key a b)]
  linarith only [ht]

end ExchangeZ50
#print axioms ExchangeZ50.switch
#print axioms ExchangeZ50.charge
