module
public import Cells50

@[expose] public section

/-! Identify the change of a move field with the corresponding
derivative on a legal square. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Forms50 Moment50
namespace Cells50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t r q : LState G L} {i : ↥(L x)}

def marked (s : LState G L) (i : ↥(L x)) (e : i.val ∈ G.legal x s.1) : Env G L x i :=
  ⟨s.1, fun y => by
    unfold mark
    split_ifs with hy
    · exact mem_erase.mpr ⟨((G.allowed _ _ _).mp e _ hy).symm,s.2 _⟩
    · exact s.2 _⟩

lemma legal (h : atSite x s t) : t.1.val x ∈ G.legal x s.1 := by
  rw [G.allowed]
  intro v hv
  rw [← h _ (fun (e : v = x) => G.loopless x (by subst v; exact hv))]
  exact t.1.2 _ _ hv

lemma from_env (u v : Env G L x i) (h : v ∈ choices y u) :
    valid x y (src u) (dst u) (src v) (dst v) :=
  ⟨only_x u, Corners49.src_at ((mem_choices _ _ _).mp h),
   Corners49.dst_at_site ((mem_choices _ _ _).mp h), only_x v⟩

theorem mark_sum (ne : x ≠ y)
    (F : LState G L → LState G L → LState G L → LState G L → ℝ) :
    (∑ i : ↥(L x), ∑ s : Env G L x i, ∑ r ∈ choices y s, F (src s) (dst s) (src r) (dst r)) =
      total x y F := by
  let R i := (univ : Finset (Env G L x i)).sigma (choices y)
  let A := univ.sigma R
  let p (a : ↥(L x)) (b : Σ _s : Env G L x a, Env G L x a) :=
    F (src b.1) (dst b.1) (src b.2) (dst b.2)
  trans ∑ a ∈ A, p a.1 a.2
  · rw [show A = univ.sigma R from rfl, Finset.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    unfold R
    rw [Finset.sum_sigma]
  refine sum_bij (fun a _ => (src a.2.1,dst a.2.1,src a.2.2,dst a.2.2))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,s,r⟩ h
    exact member.mpr (from_env s r (mem_sigma.mp (mem_sigma.mp h).2).2)
  · rintro ⟨i,s,r⟩ _ ⟨j,t,q⟩ _ h
    have eq : i = j := Subtype.ext ((dst_at s).symm.trans
      ((congrArg (fun p => p.2.1.1.val x) h).trans (dst_at t)))
    subst j
    have ht : s = t := Subtype.ext (congrArg (fun p => p.1.1) h)
    have hq : r = q := Subtype.ext (congrArg (fun p => p.2.2.1.1) h)
    subst t q
    rfl
  · rintro ⟨s,t,r,q⟩ h
    obtain ⟨a,b,c,d⟩ := member.mp h
    let i : ↥(L x) := ⟨t.1.val x, t.2 _⟩
    have e : q.1.val x = i.val := c x ne
    let s' := marked s i (legal a)
    let r' := marked r i (by rw [← e]; exact legal d)
    have ht : dst s' = t := same_colour (only_x s') a (dst_at s')
    have hq : dst r' = q := same_colour (only_x r') d ((dst_at r').trans e.symm)
    have hv : r' ∈ choices y s' := (mem_choices _ _ _).mpr (fun v hv => b v hv)
    refine ⟨⟨i,s',r'⟩, mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨mem_univ _,hv⟩⟩,?_⟩
    change (src s',dst s',src r',dst r') = (s,t,r,q)
    rw [ht,hq]
    rfl

def inc (u : ℝ) (f : LState G L → ℝ) (x y : V) (s t r q : LState G L) :=
  rate u y s *
    (Real.sqrt (rate u x r) * (f q - f r) - Real.sqrt (rate u x s) * (f t - f s))^2

lemma deriv (u : ℝ) (f : LState G L → ℝ) (ne : x ≠ y) :
    (∑ i : ↥(L x), Derivative49.site u (field (x:=x) (i:=i) u f) y) =
      total x y (inc u f x y) := mark_sum ne (inc u f x y)

theorem form (u : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) :
    Derivative49.form u f w = ∑ x, ∑ y ∈ univ.erase x, w x y * total x y (inc u f x y) := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum, deriv u f (mem_erase.mp hy).1.symm]

end Cells50
#print axioms Cells50.mark_sum
#print axioms Cells50.form
