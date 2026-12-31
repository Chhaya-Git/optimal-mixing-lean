module
public import SignStars103

@[expose] public section
/-! The two prices and the strengthened bound on centre supply. This
uses the same single-site marginal estimate, exceptional-set test and
charge as Vacant67 and Smooth68. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignVacant103
open Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56 Free45
variable {C : Type*} {G : Network V} {S : V → Finset C} {X : Finset V}
    {i : C} {t : LState (cut G X) S} {x : V} {b : ℝ} {s : Space i t}
    {d u w a H r p : ℝ}

def Rich (d a H L : ℝ) (s : Space i t) (b : ℝ) :=
  ∃ (Y : Finset V) (u w r p : ℝ), Disjoint Y X ∧
    0 < r ∧ 0 < w ∧ 0 ≤ p ∧
    average d (fun y => single b y s) ≤ u ∧
    H ≤ r*(p/(1+p)*exp (-((u+w)/(1-L)))) ∧
    3*r ≤ d/(Fintype.card V:ℝ)*
      ((Y.card:ℝ) - 100 * L * u * Fintype.card V / w^2) ∧
    100*d*Y.card + r*(2*10*Fintype.card V) ≤ (a-X.card)*r^2 ∧
    ∀ y ∈ Y, Tree (cut G X) y ∧ y ∉ s.val ∧ y ∈ domain t i ∧ p ≤ Star53.act b t y

theorem many [Nonempty V] (h : Centred45.residual G d) (hd : 0 < d) (hl : 0 < L)
    (hm : L < 1) (hb : 0 < b) (ha : ∀ x, Star53.act b t x ≤ L)
    (e : Rich d a H L s b) :
    ∃ Y, SignStable103.Large Y X d a H (fun y => Local56.P b y s) := by
  obtain ⟨Y,u,w,r,p,hY,hr,hw,hp,m,hH,h₁,h₂,h₃⟩ := e
  let f := fun y => single b y s
  let B := excess G (u+w) f
  have hj (y : V) : 0 ≤ f y ∧ f y ≤ L :=
    bounded hb (ha y) (mem_singleton_self y) s
  have hk := rare h hd hl.le f (fun y => (hj y).1) (fun y => (hj y).2) m hw
  have sz : (Y.card:ℝ) ≤ ((Y \ B).card:ℝ) + B.card := by
    have hz : Y ⊆ (Y \ B) ∪ B := by
      intro z hz
      by_cases h : z ∈ B
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    exact_mod_cast ((card_le_card hz).trans (card_union_le _ _))
  refine ⟨Y \ B,Disjoint.mono_left sdiff_subset hY,r,
    p/(1+p)*exp (-((u+w)/(1-L))),hr,by positivity,hH,?_,?_,?_⟩
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (sz.trans (add_le_add le_rfl hk))) (by positivity))
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)) le_rfl) h₂
  intro y hy
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
  obtain ⟨hg,hv,hu,ha'⟩ := h₃ y hy
  have pr := (marginal hb hm ha hg hv hu).1
  have g := small_row hb ha hz
  refine le_trans (mul_le_mul ?_ ?_ (exp_pos _).le ?_) pr
  · apply (div_le_div_iff₀ (by positivity) (by linarith only [hp,ha'])).mpr
    nlinarith only [ha']
  · exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right g (by linarith only [hm])))
  exact div_nonneg (hp.trans ha') (by linarith only [hp,ha'])
end SignVacant103
end
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignVacant103
open Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)


/-- The two uniform price bounds and the exceptional squared-field charge. -/
def Plan (ℓ C₀ J₀ j₀ a k g R : ℝ) :=
  let L := 1/b
  let N := LocalU50.N (Pins50.free G U)
  let w := Moment50.weights G U (Fintype.card C) ℓ
  let m := data (value f u b i t) b
  let μ := mass b i t
  let E := mean μ (m.E (Star53.act b t))
  let h := mean μ (Diff f u b i t w)
  let h₀ := mean μ (Diff f u b i t (Flat V))
  ∃ (z H p q β η : ℝ) (B : Star53.Space i t → Prop),
    0 < z ∧ z ≤ 1 ∧ 10*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧
    (0 ≤ E ∧ 0 ≤ h ∧ 0 ≤ h₀) ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧
    2050*q*mean μ (marks b m.F (mask N B)) ≤ β*E + η*h₀ + R ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 L (p+q) ∧
    (Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 L p ∨
      (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
        Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 (L/H) v) ∧
      ∀ s, ¬ B s → SignVacant103.Rich (exp ℓ) J₀ H L s b)

theorem apply_plan [Nonempty V] {a k g R : ℝ}
    (spec : Centred45.residual G (exp ℓ)) (hb : 4 ≤ b)
    (h : Plan f u b i t ℓ C₀ J₀ j₀ a k g R) :
    SignJoin103.Remain f u b i t ℓ C₀ J₀ j₀ a k g R := by
  obtain ⟨z,H,p,q,β,η,B,hz,hz',hl,hH,hp,hq,nn,h₁,h₂,h₃,hu,coarse,fine⟩ := h
  let d := fun s => p+q*Vacant67.hit B s
  have posb : 0 < b := by linarith
  have hs (s : Star53.Space i t) : 0 ≤ Vacant67.hit B s := by unfold Vacant67.hit; split <;> norm_num
  refine ⟨z,d,hz,hz',hl,fun s => add_nonneg hp (mul_nonneg hq (hs s)),
    ⟨H,p,q,Vacant67.hit B,_,4*z,β,η,⟨by positivity,by linarith,hp,hq⟩,nn,hs,fun _ => le_rfl,
      hu,h₁,h₂,h₃⟩,le_rfl,hH,?_,mask _ B,sees _ B,cover _ B,le_rfl⟩
  intro s
  by_cases he : B s
  · have v : d s = p+q := by simp [d,Vacant67.hit,he]
    rw [v]; exact Or.inl coarse
  have v : d s = p := by simp [d,Vacant67.hit,he]
  rw [v]; rcases fine with h|⟨hv,r⟩
  · exact Or.inl h
  have hl' : 1/b < 1 := (one_div_le_one_div_of_le (by norm_num) hb).trans_lt (by norm_num)
  refine Or.inr ⟨hv,?_⟩
  exact SignVacant103.many spec (exp_pos _) (by positivity) hl' posb
    (fun x => one_div_le_one_div_of_le posb (le_max_left _ _)) (r s he)
end SignVacant103
end
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignSmooth103
open Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)

open Vacant67
variable {a k g T A₀ : ℝ}

def Probe (b ℓ C₀ J₀ j₀ a k g A₀ T : ℝ)
    (G : Network V) (U : Finset V) (σ : G.State C) (i : C) (t : Pins50.Space G U σ) :=
  let L := 1/b
  let N := LocalU50.N (Pins50.free G U)
  ∃ z H p q β η : ℝ,
    0 < z ∧ z ≤ 1 ∧ 10*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ β ∧ 0 ≤ η ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧ 2050*q ≤ A₀ ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 L (p+q) ∧
        (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
          Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 (L/H) v) ∧
    (Background54.enough b T ℓ t i →
      ∃ (B : Star53.Space i t → Prop) (R δ W : ℝ),
        0 < W ∧ 2050*q*(8*L*R) ≤ W*η ∧ 2050*q*(4*L*δ^2*Fintype.card V) ≤ W*β ∧
        Ramp N B b R δ W ∧
        ∀ s, ¬ B s → SignVacant103.Rich (exp ℓ) J₀ H L s b)

theorem pass (hb : 4 ≤ b) (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (p : Probe b ℓ C₀ J₀ j₀ a k g A₀ T G U σ i t) :
    SignVacant103.Plan f u b i t ℓ C₀ J₀ j₀ a k g (A₀*Background54.charge f u b T ℓ i t) := by
  obtain ⟨z,H,p,q,β,η,hz,hz',hl,hH,hp,hq,hβ,hη,h₁,h₂,h₃,hA,hc,hf,e⟩ := p
  have hb' : 0 < b := by linarith
  have hd := dnn f u b i t hb' (w:=Flat V) (fun _ _ => zero_le_one)
  have he := enn f u b i t hb'
  have hn := dnn f u b i t hb' hw
  rw [charged f u b i t hb']
  by_cases hs : Background54.enough b T ℓ t i
  · rw [ite_eq_left hs,mul_zero]
    obtain ⟨B,R,δ,W,hW,hR,hδ,hr,hv⟩ := e hs
    refine ⟨z,H,p,q,β,η,B,hz,hz',hl,hH,hp,hq,⟨he,hn,hd⟩,h₁,h₂,h₃,?_,hc,Or.inr ⟨hf,hv⟩⟩
    have h' : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hat (x : V) : Star53.act b t x ≤ 1/b :=
      one_div_le_one_div_of_le hb' (le_max_left _ _)
    rw [add_zero]
    exact charge_by hW hq hd he (averaged hb' (by positivity) h' hat f u hr) hR hδ
  rw [ite_eq_right hs]
  refine ⟨z,H,p,q,β,η,fun _ => True,hz,hz',hl,hH,hp,hq,⟨he,hn,hd⟩,h₁,h₂,h₃,?_,hc,
    Or.inr ⟨hf,fun _ n => (n trivial).elim⟩⟩
  exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg hβ he) (mul_nonneg hη hd))
    ((mul_le_mul_of_nonneg_left (full f u b i t hb' _ _) (by positivity : 0 ≤ 2050*q)).trans
      (mul_le_mul_of_nonneg_right hA he))
end SignSmooth103
end
#print axioms SignVacant103.many
#print axioms SignVacant103.apply_plan
#print axioms SignSmooth103.pass
