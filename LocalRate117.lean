module
public import Gain117
public import TiltBound117
public import Decorate117
public import Expectations117
public import EdgeKL117
public import Radius117
public import Distance117

@[expose] public section

/-! Finite local estimate common to both moment calculations. The test uses only the empirical directed edge frequencies. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}
  {N : C → Finset C} {F : C → C → ℝ} {A M D W : ℝ}
  {x : C → ℝ} {P ν : C → (Fin d → C) → ℝ}

theorem local_rate117 (hd : 0 < d)
    (hc : (Fintype.card C:ℝ) = A) (hcard : ∀ i, ((N i).card:ℝ) = D)
    (hA : 0 < A) (hD : 0 < D) (hm : M = A*D) (hW : 0 < W)
    (hν : ∀ a, Law (ν a)) (hn : ∀ a z, 0 < ν a z → ∀ i, z i ∈ N a)
    (h₁ : ∀ a i b, (∑ z, if z i = b then ν a z else 0) =
      if b ∈ N a then 1/D else 0)
    (h₂ : ∀ u : C → C → ℝ, (∑ a, ∑ z, ν a z * (∑ i, u a (z i))^2) =
      (d:ℝ)/D * varForm117 N F d u)
    (hw : ∀ f : C → C → ℝ, (∀ i j, f i j = f j i) →
      (∑ i, rowMass117 N f i) = 0 → witness117 N F D d f)
    (hx : Law x) (hp : ∀ a, 0 < x a → Law (P a))
    (hu : ∀ a, 0 < x a → ∀ z, 0 < P a z → 1/A * ν a z = 1/W)
    (hr : ∀ a b, x a * freq (P a) b = x b * freq (P b) a)
    (hb : close117 N M x P (radius117 d M)) :
    (entropy x + ∑ a, x a * entropy (P a)) -
      (d:ℝ)/2*entropy (fun p : C × C => x p.1 * freq (P p.1) p.2) ≤
    log W - (d:ℝ)/2*log M - (M/10)*energy117 N M x P := by
  have hM : 0 < M := hm.symm ▸ mul_pos hA hD
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : Law (fun _ : C => 1/A) := by
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,hc,mul_one_div,div_self hA.ne']
  have hs (a : C) (ha' : 0 < x a) (z) (hz : 0 < P a z) : ∀ i, z i ∈ N a := by
    apply hn
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 1/A)
    rw [hu a ha' z hz]
    positivity
  let y := fun a b => x a * freq (P a) b
  have hy : Law (fun p : C × C => y p.1 p.2) :=
    (joint117 hx (fun a h => freq_law (hp a h) hd)).1
  have ho := off117 hd hx hp hs
  have hz := zero_mass117 (y:=y) hcard hM (by rw [hc,hm]) hy ho
  let X := shift117 M x P
  let u := test117 N D d X
  have ht : (∑ i, rowMass117 N u i) = 0 := test_zero117 hcard hD hd' X hz
  have hw' := hw X (fun a b => by unfold X shift117; rw [hr a b]) hz
  obtain ⟨he,hsco⟩ := radius_test117 (x:=X) hcard hD hd' hM
    (fun i j hj => (hb i j hj).le)
  have hη : 0 < 1/(100*(d:ℝ)) := by positivity
  have hη1 : 1/(100*(d:ℝ)) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hd'])
  have hE := edge_bound117 (y:=y) hM hη hη1 hy ho hz he
  obtain ⟨hμ,hchain⟩ := joint117 hx hp
  have hν' := (joint117 ha (fun a _ => hν a)).1
  have href (p : C × (Fin d → C)) (h : 0 < x p.1 * P p.1 p.2) :
      1/A * ν p.1 p.2 = 1/W := by
    obtain ⟨h₃,h₄⟩ := joint_pos117 (P:=P) hx h
    exact hu _ h₃ _ h₄
  have hT := tilt_bound117 hμ hν' hW href (score_zero117 A M h₁ ht)
    (fun p h => exp_bound117 hη hη1 (hsco d rfl p.1 p.2
      (hn _ _ (pos_of_mul_pos_right h (by positivity : 0 ≤ 1/A)))))
  rw [score_mean117 M hd ho ht,score_second117 hA hD hm (h₂ u),hchain] at hT
  have hg := gain117 hcard hD hd' hM hw' hT hE
  change _ ≤ _ - (M/10)*normSq117 N X
  unfold y at hg
  linarith only [hg]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.local_rate117
