module
public import JSGroupTransfer
public import JSMixture

@[expose] public section

/-! Apply the mixture lemma once to the sum over the whole label space. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1200000

variable {q n m d : ℕ} {V : Type} [Fintype V]
    {f : Fin n → Fin q} {w : Slots m → Fin q}

def weakBits (f : V → Fin q) (C : Stub V d → Label (Fin q)) (g : Stub V d → Bool)
    (v : V) : Prop :=
  ∃ i, i ≠ f v ∧ ∀ s : Stub V d, s.1 = v → (C s).2 = i → g s = true

def affected (f : V → Fin q) (C : Stub V d → Label (Fin q)) (g : Stub V d → Bool)
    (i : Label (Fin q)) :=
  (pool univ C i).filter fun s => weakBits f C g s.1

def earlyBits (C : Stub V d → Label (Fin q)) (g : Stub V d → Bool)
    (i : Label (Fin q)) :=
  (pool univ C i).filter fun s => g s = true

def unsafeBits (f : V → Fin q) (C : Stub V d → Label (Fin q)) (g : Stub V d → Bool) : Prop :=
  ¬∀ i : Label (Fin q), i ≠ i.swap → (affected f C g i).card + (affected f C g i.swap).card <
    (earlyBits C g i).card

lemma bad_of_bits (f : V → Fin q) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) : unsafeBits f C (front k ∘ r) ↔ broken f C k r := by
  have he (i) : earlyBits C (front k ∘ r) i = early C k r i := by
    ext s
    simp [earlyBits,early,front]
  have ha (i) : affected f C (front k ∘ r) i = risk f C k r i := by
    ext s
    simp [affected,risk,weakBits,vulnerable,front]
  simp only [unsafeBits,ha,he,broken,safe]

def riskMass (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) (g : Stub (Fin n) d → Bool) :=
  ∑ C ∈ assignments d f w, if unsafeBits f C g then (1:ℝ) else 0

lemma risk_sum (f : Fin n → Fin q) (w : Slots m → Fin q) (d k : ℕ) :
    (↑(∑ C ∈ assignments d f w, badRanks f C k) : ℝ) =
      ∑ r : Rank (Stub (Fin n) d), riskMass d f w (front k ∘ r) := by
  unfold riskMass
  rw [sum_comm,Nat.cast_sum]
  apply sum_congr rfl
  intro C _
  unfold badRanks
  rw [←sum_boole]
  refine sum_congr (by ext; simp) fun r _ => ?_
  simp [bad_of_bits]

def flags (a : ℝ) (b : Bool) := if b then 3*a else 1-3*a

lemma flag_law (hd : 0 < d) (hz : coreZone150 d q) :
    Law (flags (JSCore.fraction d q)) := by
  have ht : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  have ha := (JSCore.frac hd hz).1
  have hu : 3*JSCore.fraction d q ≤ 1 := by
    unfold JSCore.fraction
    linarith only [show 0 ≤ (q:ℝ)*log d / d by positivity]
  refine ⟨fun b => ?_,?_⟩
  · exact ite_nonneg (by positivity) (sub_nonneg.mpr hu)
  simp [flags]

lemma risk_of_marks {p : Bool → ℝ} (hp : Law p) {ε : ℝ}
    (h : ∑ g, iid118 p g * riskMass d f w g ≤ (assignments d f w).card * ε) :
    ∃ k, riskBound d f w k ε := by
  obtain ⟨k,_,hk⟩ := choose_cut p hp.nn hp.total (riskMass d f w)
  refine ⟨k,?_⟩
  unfold riskBound
  rw [risk_sum]
  have hh : ∑ g, iid118 p g * riskMass d f w g ≤ (assignments d f w).card * ε := h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (rankCount (Fin n) d:ℝ) by positivity)).trans_eq (by ring))
  refine le_trans ?_ (le_trans hk ?_)
  · exact (sum_congr (by ext; simp) fun _ _ => rfl).le
  unfold rankCount
  have eq : ∀ (X : Type) (A B : Fintype X), @Fintype.card X A = @Fintype.card X B :=
    fun _ _ _ => by congr 1; exact Subsingleton.elim _ _
  exact le_of_eq (congrArg₂ (· * ·) (congrArg Nat.cast (eq _ _ _))
    (sum_congr (by ext; simp) fun _ _ => rfl))

def iidRisk (c : ℝ) (d q : ℕ) : Prop :=
  ∀ᶠ n in evenSizes115 d, ∀ m, n*d = 2*m →
    ∀ f : Fin n → Fin q, JSCore.balanced (JSCore.fraction d q) (JSCore.classes f) →
    ∀ w : Slots m → Fin q, SlotsBF50.allowed (· ≠ ·) w → JSCore.largePools d f w →
      HistBE50.freq w = (fun i => HistBE50.freq f i * d) →
      ∑ g, iid118 (flags (JSCore.fraction d q)) g * riskMass d f w g ≤
        (assignments d f w).card * exp (-(n:ℝ)*(c*penalty150 d q))

theorem saving_of_iid {c : ℝ} (hd : 0 < d) (hz : coreZone150 d q) (hc : c ≤ 1/64)
    (H : iidRisk c d q) : saving150 c d q := by
  apply saving_of_risk hd hz hc
  exact H.mono fun _ h m hm f hb w hw hp hf =>
    risk_of_marks (flag_law hd hz) (h m hm f hb w hw hp hf)

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.saving_of_iid
