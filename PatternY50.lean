module
public import Random50Replay

@[expose] public section

/-! The product measure assigns the same probability to every
pattern with the same number of successes. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace PatternY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

def occurs (S D : Finset E) (s : Bits E) := ∀ e ∈ S, s e = decide (e ∈ D)

def weight (p : ℝ) (n k : ℕ) := p^k * (1-p)^(n-k)

lemma update {e : E} {S : Finset E} (D : Finset E) (he : e ∉ S) (p : ℝ) :
    step p e (fun s => ind (occurs (insert e S) D s)) =
      fun s => (if e ∈ D then p else 1-p)*ind (occurs S D s) := by
  funext t
  have test (i : Bool) : occurs (insert e S) D (set t e i) ↔
      i = decide (e ∈ D) ∧ occurs S D t := by
    simp only [occurs,forall_mem_insert,set_same]
    exact and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk =>
      by rw [set_diff t (show k ≠ e by rintro rfl; exact he hk) i])
  by_cases h : e ∈ D <;> simp [step,test,h,ind]

lemma pattern (p : ℝ) (D : Finset E) {l : List E} (hd : l.Nodup) (s : Bits E) :
    mean p l (fun t => ind (occurs l.toFinset D t)) s =
      ∏ e ∈ l.toFinset, if e ∈ D then p else 1-p := by
  induction l with
  | nil => simp [mean,occurs,ind]
  | cons e l ih =>
    obtain ⟨he,hd⟩ := List.nodup_cons.mp hd
    have hn : e ∉ l.toFinset := by simpa using he
    rw [mean,List.toFinset_cons,update D hn,BitsT50.mul,ih hd,prod_insert hn]

theorem atom (p : ℝ) {D S : Finset E} (h : D ⊆ S) (s : Bits E) :
    mean p S.toList (fun t => ind (occurs S D t)) s = weight p S.card D.card := by
  have he := pattern p D S.nodup_toList s
  rw [toList_toFinset] at he
  have h₁ : S.filter (fun e => e ∈ D) = D := by ext e; simp; exact fun he => h he
  have h₂ : S.filter (fun e => e ∉ D) = S \ D := by ext e; simp
  rw [he,prod_ite,h₁,h₂,prod_const,prod_const,card_sdiff_of_subset h]
  rfl

end PatternY50
#print axioms PatternY50.atom
