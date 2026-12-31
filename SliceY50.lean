module
public import ProfileY50

@[expose] public section

/-! Among labelled simple graphs with a given total degree,
the regular degree sequence maximises the number of realisations
when the average degree is an integer. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace SliceY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 ProfileY50 SwitchY50 MovesY50

def slice (f : V → ℕ) : Family V :=
  (GraphY50.all V).powerset.filter (fun D => deg D = f)

def regular (V : Type*) [Fintype V] (d : ℕ) : Family V :=
  slice (fun _ => d)

def layer (V : Type*) [Fintype V] (m : ℕ) : Family V :=
  powersetCard m (GraphY50.all V)

variable {f : V → ℕ} {D : Links V}

lemma mem : D ∈ slice f ↔ D ⊆ GraphY50.all V ∧ deg D = f := by
  simp [slice]

lemma subset (h : Fintype.card V*d = 2*m) : regular V d ⊆ layer V m := by
  intro D hD
  obtain ⟨h₁,h₂⟩ := mem.mp hD
  have hh := handshake h₁
  rw [h₂,sum_const,card_univ,smul_eq_mul,h] at hh
  exact mem_powersetCard.mpr ⟨h₁,by omega⟩

lemma step (ha : d < f a) (hb : f b < d) :
    (slice f).card ≤ (slice (slide f a b)).card := by
  refine TransportY50.transfer (a:=a) (b:=b) ?_ ?_
  · intro D hD
    rw [(mem.mp hD).2]
    exact hb.trans ha
  intro D hD y hy
  obtain ⟨h₁,h₂⟩ := mem.mp hD
  refine mem.mpr ⟨valid hy h₁,funext fun v => ?_⟩
  have he := degrees hy v
  rw [h₂] at he
  unfold slide
  by_cases hv : v = a
  · subst v; rw [ite_eq_left rfl] at *; omega
  rw [ite_eq_right hv] at *
  omega

theorem maximal (ht : ∑ v, f v = Fintype.card V*d) : (slice f).card ≤ (regular V d).card := by
  suffices ∀ n, ∀ f : V → ℕ, deficit f d = n → (∑ v, f v) = Fintype.card V*d →
      (slice f).card ≤ (regular V d).card from this _ f rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn ht
    by_cases h : f = fun _ => d
    · rw [h]; exact le_rfl
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sites ht h
    exact (step ha hb).trans (ih _ ((ProfileY50.step ha hb).trans_eq hn)
      (slide f a b) rfl ((total ha b).trans ht))

end SliceY50
#print axioms SliceY50.subset
#print axioms SliceY50.maximal
