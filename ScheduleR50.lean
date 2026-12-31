module
public import InitialR50

@[expose] public section

/-! Sufficient numerical conditions for all the product tests.
Index zero is the initial test and index j+1 is grid level j. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace ScheduleR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open ScaleR50 WitnessR50
variable {p₀ ℓ b : ℝ} {k₀ k N : ℕ}

def rule (n q m : ℕ) (d r H z : ℝ) :=
  ∃ A R, Scale n q m d r H z A R ∧ 32 * log d ≤ exp A * H * z

structure Schedule (n q M k₀ k N : ℕ) (d p₀ ℓ b : ℝ) : Prop where
  size : 8 ≤ d
  degree : (q:ℝ) ≤ d
  margin : p₀ < 1
  order : k ≤ k₀
  lower : 320 * log ℓ ≤ 2*(k:ℝ)
  palette : k₀ ≤ q
  fixed : rule n q k₀ d (p₀*n+M+1) (1/500) (2*k+5)
  grid : ∀ j ≤ N, rule n q k d ((n:ℝ)/200+M+1) (1/(ScalesD50.r j)^10)
    (2/ScalesD50.price (b/ℓ) j+5)

def issue (G : Network V) (C : Type*) [Fintype C] (M k₀ k : ℕ) (d p₀ ℓ b : ℝ) : ℕ → Prop
  | 0 => Bad G C k₀ d (p₀*Fintype.card V+M+1) (1/500) (2*k+5)
  | j+1 => Bad G C k d ((Fintype.card V:ℝ)/200+M+1) (1/(ScalesD50.r j)^10)
      (2/ScalesD50.price (b/ℓ) j+5)

variable (L : Schedule (Fintype.card V) (Fintype.card C) M k₀ k N d p₀ ℓ b)
include L

theorem bounds (hs : Centred45.residual G d) (hp : BoundsE50.Poor G C p₀ k₀)
    (h : ∀ i ∈ range (N+2), ¬issue G C M k₀ k d p₀ ℓ b i) :
    BoundsE50.Bounds G C p₀ ℓ b M k₀ k N := by
  refine ⟨L.margin,L.order,L.lower,L.palette,hp,?_,?_⟩
  · intro P hP _ he
    have hz := h 0 (by simp)
    rw [issue] at hz
    exact (InitialR50.transfer hs hz P hP he).trans_eq (by ring)
  intro P hP _ he j hj
  have hz := h (j+1) (mem_range.mpr (by omega))
  rw [issue] at hz
  exact (InitialR50.transfer hs hz P hP he).trans_eq (by ring)

variable [Nonempty V]

theorem level (i : ℕ) (hi : i ∈ range (N+2)) :
    prob (d/Fintype.card V) (fun s : Sample V => issue (graph s) C M k₀ k d p₀ ℓ b i) ≤
      SmallR50.margin (Fintype.card V) d := by
  cases i with
  | zero =>
    obtain ⟨A,R,hA,he⟩ := L.fixed
    exact SmallR50.rare hA L.size L.degree he
  | succ j =>
    have hj : j ≤ N := by rw [mem_range] at hi; omega
    obtain ⟨A,R,hA,he⟩ := L.grid j hj
    exact SmallR50.rare hA L.size L.degree he

end ScheduleR50
#print axioms ScheduleR50.bounds
#print axioms ScheduleR50.level
