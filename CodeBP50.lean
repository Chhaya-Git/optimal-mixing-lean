module
public import SmallBP50

@[expose] public section

/-! Signed integer test levels with a marked zero label. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB TiltBO50 ScalarBO50 TailBO50 EnsembleY50 RangeF50
namespace CodeBP50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s q : ℕ} {ℓ r x y u B z : ℝ}

abbrev Letter (k : ℕ) := Option Bool × Option (Bool × Fin k)

def noneAt (k : ℕ) : Letter k := (none,none)

def sign (b : Bool) : ℝ := if b then -1 else 1

def left : Letter k → ℝ := fun i => match i.1 with
  | none => 0
  | some y => sign y

def right : Letter k → ℝ := fun i => match i.2 with
  | none => 0
  | some p => sign p.1 * (p.2.val+1)

lemma size (hk : k ≤ d) (hd : 0 < d) : Fintype.card (Letter k) ≤ 9*d := by
  simp [Letter,Fintype.card_option]
  omega

lemma unit (i : Letter k) : |left i| ≤ 1 := by
  rcases i with ⟨_|b,u⟩
  · simp [left]
  cases b <;> simp [left,sign]

lemma limit (i : Letter k) : |right i| ≤ k := by
  rcases i with ⟨u,_|⟨b,j⟩⟩
  · simp [right]
  have h : (j.val:ℝ)+1 ≤ k := by exact_mod_cast j.isLt
  change |sign b * ((j.val:ℝ)+1)| ≤ _
  rw [abs_mul,show |sign b| = 1 by cases b <;> simp [sign],one_mul,abs_of_nonneg (by positivity)]
  exact h

def test (d k : ℕ) (ℓ : ℝ) (G : Network V) :=
  ∀ w : V → Letter k,
    form G (d/(Fintype.card V:ℝ)) (left ∘ w) (right ∘ w) ≤
      cost ℓ (d/(Fintype.card V:ℝ)) k (mass (left ∘ w)) (energy (right ∘ w))
        (WordsBP50.support (noneAt k) w).card

def event (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  ∀ k, 1 ≤ k → k ≤ d → test d k ℓ G

lemma outside (w : V → Letter k) (x : V) (hx : x ∉ WordsBP50.support (noneAt k) w) :
    (left ∘ w) x=0 ∧ (right ∘ w) x=0 := by
  have he : w x = noneAt k := by simpa [WordsBP50.support] using hx
  simp [he,noneAt,left,right]

end CodeBP50
#print axioms CodeBP50.limit
