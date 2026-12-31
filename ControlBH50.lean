module
public import CancelBG50

@[expose] public section

/-! Deterministic data for the balanced-colouring second moment. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50 SlotsBF50
open FirstBF50 JointBG50 OverlapBG50 CancelBG50
namespace ControlBH50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

structure Data (n d k m s t : ℕ) (ℓ : ℝ) extends Admissible k d ℓ where
  vertices : 0 < n
  edges : 0 < m
  order : n*d = 2*m
  classes : k*s = n
  types : k*(k-1)*t = m
  stubs : s*d = 2*(k-1)*t

def singles (V I : Type*) [Fintype V] [Fintype I] (s : ℕ) :=
  slice V (fun _ : I => s)

def doubles (V I : Type*) [Fintype V] [Fintype I] (s : ℕ) :=
  (univ : Finset (V → I × I)).filter (fun g => overlap g s)

def one (n m : ℕ) (I : Type*) [Fintype I] := price I n + price (OffBF50.Labels I) m

def two (n m : ℕ) (I : Type*) [Fintype I] := price (I × I) n + budget (I × I) m

variable (H : Data (Fintype.card V) d (Fintype.card I) m s t ℓ)
include H

lemma first :
    exp (-one (Fintype.card V) m I) * scale (Fintype.card V) (Fintype.card I) m ≤
      ∑ g ∈ singles V I s, prob (d:=d) (m:=m) (succeeds (· ≠ ·) g) := by
  have hc := SampleBE50.balanced V I s H.vertices H.classes
  have hs (g : V → I) (hg : g ∈ singles V I s) :=
    FirstBF50.lower g H.order H.edges H.min H.types
      (fun i => by rw [HistBE50.mem.mp hg]; exact H.stubs)
  refine le_trans ?_ (sum_le_sum hs)
  rw [sum_const,nsmul_eq_mul,one,neg_add,exp_add,scale]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (exp_pos _).le (pow_nonneg (FirstBF50.pos H.min).le m)))
  exact le_of_eq (by ring)

lemma fixed (f : I × I → ℕ) (hf : f ∈ (doubles V I s).image freq) :
    (∑ g ∈ doubles V I s with freq g = f, prob (d:=d) (m:=m) (succeeds both g)) ≤
      exp (budget (I × I) m) * scale (Fintype.card V) (Fintype.card I) m ^ 2 := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
  let p := empirical (freq w) (Fintype.card V)
  have hp : Profile p := JointBG50.profile w H.vertices H.classes (mem_filter.mp hw).2
  let S := (doubles V I s).filter (fun g => freq g = freq w)
  have hh (g : V → I × I) (hg : g ∈ S) :
      prob (d:=d) (m:=m) (succeeds both g) ≤ exp (budget (I × I) m)*MatchBF50.total both p^m := by
    have h := MatchBF50.upper both g H.order H.edges
    rw [(mem_filter.mp hg).2] at h
    exact h
  have hs : S ⊆ slice V (freq w) := fun _ h => HistBE50.mem.mpr (mem_filter.mp h).2
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans
    (ClassBG50.count V _ H.vertices (HistBE50.total w))
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right he
    (mul_nonneg (exp_pos _).le (pow_nonneg (OverlapBG50.nonneg hp) m))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (CancelBG50.bound hp H.toAdmissible H.order) (exp_pos _).le

theorem second :
    (∑ g ∈ doubles V I s, prob (d:=d) (m:=m) (succeeds both g)) ≤
      exp (two (Fintype.card V) m I) * scale (Fintype.card V) (Fintype.card I) m ^ 2 := by
  have he : ∀ g ∈ doubles V I s, freq g ∈ (doubles V I s).image freq :=
    fun _ hg => mem_image_of_mem _ hg
  rw [← sum_fiberwise_of_maps_to he]
  refine (sum_le_sum (fixed H)).trans ?_
  rw [sum_const,nsmul_eq_mul,two,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (ClassBG50.price_bound _ _) (by positivity)

end ControlBH50
#print axioms ControlBH50.first
#print axioms ControlBH50.second
