module
public import Concentrate123
public import Model120

@[expose] public section

/-! Uniform concentration of the empirical directed edge law. The score of a
single allowed edge measures its empirical deviation exactly, for every word
assignment. This estimate does not require the return event. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

theorem concentrate_many123 {A B : Type} [Fintype A] [Fintype B] {μ : A → ℝ}
    {X : B → A → ℝ} {L : ℝ} (hm : Law μ)
    (hz : ∀ b, (∑ a, μ a * X b a) = 0) (hL : 0 < L) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (V : Type) [Fintype V] [Nonempty V],
      (∑ f : V → A, if ∃ b, (Fintype.card V:ℝ)*L ≤ |∑ v, X b (f v)|
        then iid118 μ f else 0) ≤ K*ρ^Fintype.card V := by
  choose r hr hr' ht using fun b => concentrate123 hm (hz b) hL
  let S := insert (1/2 : ℝ) (univ.image r)
  obtain ⟨ρ,hρ,hmax⟩ := exists_max_image S id ⟨1/2,mem_insert_self _ _⟩
  have hpos : 0 < ρ :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hmax _ (mem_insert_self _ _))
  have hlt : ρ < 1 := by
    rcases mem_insert.mp hρ with h|h
    · rw [h]; norm_num
    obtain ⟨b,_,hb⟩ := mem_image.mp h
    rw [←hb]
    exact hr' b
  have hle (b : B) : r b ≤ ρ := hmax _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ b)))
  refine ⟨((Fintype.card B:ℝ)+1)*2,ρ,by positivity,hpos,hlt,?_⟩
  intro V _ _
  let w (b : B) (f : V → A) :=
    if (Fintype.card V:ℝ)*L ≤ |∑ v, X b (f v)| then iid118 μ f else 0
  calc
    _ ≤ ∑ f : V → A, ∑ b, w b f := by
      refine sum_le_sum fun f _ => ?_
      have hn (b : B) (_ : b ∈ univ) : 0 ≤ w b f :=
        ite_nonneg ((iid_law118 hm).nn f) le_rfl
      split
      · rename_i hf
        obtain ⟨b,hb⟩ := hf
        exact (show iid118 μ f = w b f from (ite_eq_left hb).symm).trans_le
          (single_le_sum hn (mem_univ b))
      exact sum_nonneg hn
    _ ≤ ∑ _b : B, 2*ρ^Fintype.card V := by
      rw [sum_comm]
      exact sum_le_sum fun b _ => (ht b V).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr b).le (hle b) _) (by norm_num))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,←mul_assoc]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {N : C → Finset C} {F : C → C → ℝ} {d : ℕ}
  {M D : ℝ} {μ : marked118 C d → ℝ}

def edgeTest123 (M : ℝ) (a b i j : C) := (if (i,j) = (a,b) then (1:ℝ) else 0) - 1/M

theorem Model120.edge_zero123 (H : Model120 N F D M μ) {a b : C} (hb : b ∈ N a) :
    (∑ p, μ p * score117 d M (edgeTest123 M a b) p) = 0 := by
  apply H.mean
  refine zero_mass117 (y:=fun i j => if (i,j) = (a,b) then 1 else 0)
    H.card H.mp H.size ?_ ?_
  · exact ⟨fun p => ite_nonneg zero_le_one le_rfl,by simp⟩
  intro i j hj
  apply ite_eq_right
  rintro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact hj hb

theorem edge_total123 (hd : 0 < d) (f : V → marked118 C d) (M : ℝ) (a b : C) :
    (∑ v, score117 d M (edgeTest123 M a b) (f v)) =
      (Fintype.card V:ℝ)*((d:ℝ)*M)*shift117 M (centre115 f) (words115 f) a b := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let g := fun p : C × C => (if p = (a,b) then (1:ℝ) else 0) - 1/M
  have he : ∑ p, emp115 (ports115 f) p * g p = emp115 (ports115 f) (a,b) - 1/M := by
    simp [g,mul_sub,mul_ite,sum_sub_distrib,←sum_mul,(empirical_law115 (ports115 f)).total]
  calc
    _ = M * ∑ s, g (ports115 f s) := by rw [Fintype.sum_prod_type,mul_sum]; rfl
    _ = _ := by
      rw [empirical_avg115,he,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,ports_shift120]
      ring

theorem Model120.outside (H : Model120 N F D M μ) {L : ℝ} (hL : 0 < L) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (V : Type) [Fintype V] [Nonempty V],
      (∑ f : V → marked118 C d, if ¬close117 N M (centre115 f) (words115 f) L
        then iid118 μ f else 0) ≤ K*ρ^Fintype.card V := by
  let B := {p : C × C // p.2 ∈ N p.1}
  let X (p : B) := score117 d M (edgeTest123 M p.val.1 p.val.2)
  have hM := H.mp
  have hd := H.dp
  obtain ⟨K,ρ,hK,hρ,hρ',ht⟩ := concentrate_many123 (X:=X) H.law
    (fun p => H.edge_zero123 p.property) (show 0 < (d:ℝ)*M*L by positivity)
  refine ⟨K,ρ,hK,hρ,hρ',?_⟩
  intro V _ _
  refine le_trans ?_ (ht V)
  refine sum_le_sum fun f _ => ?_
  split
  · rename_i hf
    unfold close117 at hf
    push Not at hf
    obtain ⟨a,b,hb,hl⟩ := hf
    refine le_of_eq (ite_eq_left ?_).symm
    refine ⟨⟨(a,b),hb⟩,?_⟩
    change (Fintype.card V:ℝ)*((d:ℝ)*M*L) ≤ |∑ v, score117 d M (edgeTest123 M a b) (f v)|
    rw [edge_total123 hd,abs_mul,abs_of_nonneg (by positivity : 0 ≤
      (Fintype.card V:ℝ)*((d:ℝ)*M)),←mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  exact ite_nonneg ((iid_law118 H.law).nn f) le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.concentrate_many123
#print axioms PaperB.Overlap107.Model120.edge_zero123
#print axioms PaperB.Overlap107.edge_total123
#print axioms PaperB.Overlap107.Model120.outside
