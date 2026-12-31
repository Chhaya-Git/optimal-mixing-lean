module
public import Frame105
public import Budget105
public import Centre105

@[expose] public section
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Cutoff45 Shape45 Geometry45 Boundary44
open Rare44 (ind ind_pos ind_neg ind_nonneg)
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}


variable (H : Frame G L ℓ b)
include H

/-- If few neighbours are short, the single independent experiment
already gives the desired tail event. No walks of failed tests are needed. -/
theorem root (s : LState G L) (g p x : V)
    (ht : ¬lev G.nb (Frame45.short L b s) (2*Size45.D ℓ) 1 g) :
    EndPass L b (S G g p x) s g := by
  let A := S G g p x
  have hp : 0 < b := by linarith only [H.scale,H.min]
  have hm : 2 ≤ lim b := by
    have h : 2 ≤ (lim b:ℝ) := by
      unfold lim
      linarith only [H.scale,H.min,Nat.le_ceil (1/100*b)]
    exact_mod_cast h
  have hs : A ⊆ G.nb g := S_sub G g p x
  have hk : (Root44.skips L (lim b) A s).card ≤ 2*Size45.D ℓ := by
    have hl : ((G.nb g).filter (Frame45.short L b s)).card ≤ 2*Size45.D ℓ := not_lt.mp ht
    refine le_trans (card_le_card ?_) hl
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hs hy,?_⟩
    have he' : (act L s y).card < lim b := he
    unfold Frame45.short
    linarith only [inactive.mp he',hp]
  have hq : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr H.hq
  have hc : (Fintype.card C:ℝ)-ℓ^2 ≤ (L g).card := by
    have he : ((univ \ L g).card:ℝ) + (L g).card = Fintype.card C := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (L g))).trans card_univ
    linarith only [H.bans g,he]
  have ht' : ((G.nb g \ A).card:ℝ) ≤ 4 := by
    exact_mod_cast BandSimple103.cost G g p x H.ball.1
  have hs' : (A.card:ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hs)).trans (H.deg g)
  obtain ⟨cost,size⟩ := budget H.min H.scale hq H.ratio H.many (Nat.cast_nonneg _) hs' hc ht'
  refine (Root44.short_root L (lim b) hm (S_indep G g p x) hs s hk
    (by positivity : 0 ≤ exp ℓ/Fintype.card C + 1) hp.le cost size).trans ?_
  exact exp_le_exp.mpr (by linarith only [hp])

omit H in
def setup (H : Frame G L ℓ b) (x : V) :
    Boundary44.Setup (LState G L) V (V × V) where
  N := G.nb
  T0 := Frame45.short L b
  D0 := Size45.D ℓ
  D0_pos := lt_of_lt_of_le (by decide : 0 < 16) (Size45.lower H.min)
  vtx := Prod.fst
  C := Cdir G x
  child_nbr := by
    intro u j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    exact I_mem G hy
  child_inj := by
    intro u j hj k hk e
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact congrArg (fun a => (a,u.1)) e
  R := fun s _ u => EndPass L b (S G u.1 u.2 x) s u.1
  base := fun s u h => root H s u.1 u.2 x h

variable (x : V)

lemma coverage (z : V) :
    ((((setup H x).N z).filter ((setup H x).missed (z,z))).card : ℝ) ≤
      (setup H x).D0 / 4 := by
  have hsub : ((setup H x).N z).filter ((setup H x).missed (z,z)) ⊆ G.nb z \ I G z z x := by
    intro v hv
    obtain ⟨hn, hm⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hn, fun hi => hm (v,z) (mem_image.mpr ⟨v,hi,rfl⟩) rfl⟩
  have hn := (card_le_card hsub).trans (BandSimple103.cost_I G z z x H.ball.2)
  have hh : ((((setup H x).N z).filter ((setup H x).missed (z,z))).card : ℝ) ≤ 12 := by
    exact_mod_cast hn
  exact RelaxSize103.coverage H.min hh


theorem centre (z : V) (a : Option (Fin 0 × V × V)) (s : LState G L) :
    (centreDraw G L b x z a).hit (fun t =>
      (setup H x).toLevels.centreEv 0 t (setup H x).short
       (⌈((setup H x).D0 : ℝ) / 4⌉₊ : ℝ) (z,z) a) s ≤ exp (-(exp ℓ / ℓ^10)) :=
  centre_hit (setup H x) rfl rfl (fun _ _ => rfl) H.min H.scale (H.deg z) a s

end High105
#print axioms High105.root
#print axioms High105.setup
#print axioms High105.coverage
#print axioms High105.centre
