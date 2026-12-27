import CoulombR3.Section3.SpreadPosition
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂) (c : clear a)

variable (field : Kick.Field B L) (ap : 0 < A) (g : loose a pair)
    (sm : Fintype.card a.J.verts ≤ l) (wn : 0 ≤ W)
    (tame : Tame p₁ P B L t₀ z₂ W)
    (room : BridgeRoom a B A hn hc pair (W*spread a t₀ pair))
    {u₁ J₂ F Y₁ : ℝ}

include vc tame in
lemma compact (bd : TreeVolume.Bounded r B A n) (l : W+sizeR r B ≤ R) :
    (actualLayout p₁).initial B L (record a (project a.q t₀) z₂) ∈ Lag.boxPhase R a.J.verts := by
  intro y
  have m := tame y 0 ⟨(Kick.zero B).1,(physical vc.1.phys.first).nn⟩
  rw [discrepancy,←actual_initial p₁ y (Kick.zero B),Lag.move_at (Kick.zero B),
      (L.flow (Kick.zero B) _).initial (Kick.zero B)] at m
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,ne⟩ := exists_ne (code a y)
  have v := (bd P vc.1.phys _ _ ne.symm 0 ⟨le_rfl,(physical vc.1.phys.first).nn⟩).root
  have e : actual P (code a y) 0 = history P 0 (code a y) := by
    simp [actual,castPin,pin]
  rw [e] at m
  have b := (norm_le_norm_sub_add ..).trans ((add_le_add m v).trans l)
  exact ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le _).trans b),
    mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans b)⟩

include vc l₀ rel c field ap g sm wn tame room
lemma relative (b : (3*l+2)*W ≤ J₂*u₁) (ht : t₀ (side a pair) ∈ Icc (-B.Tbar) P.t₁) :
    (actualLayout p₁).Close pair.1 pair.2 B L J₂ u₁ (spread a t₀ pair)
      (record a (project a.q t₀) z₂) (t₀ (side a pair)) (wave P a pair (t₀ (side a pair))) := by
  have h := Icc_subset_Icc_right (l₀.realizes vc).ends ht
  have v : 2*W ≤ J₂*u₁ := le_trans (mul_le_mul_of_nonneg_right (by simp) wn) b
  constructor
  · rw [actual_initial p₁ _ h,actual_initial p₁ _ h,←Prod.fst_sub,wave,sub_sub_sub_comm]
    refine (closespread vc l₀ rel c field ap g sm wn tame room ht).trans ?_
    rw [mul_right_comm J₂]
    exact mul_le_mul_of_nonneg_right b (width_nn ..)
  rw [actual_initial p₁ _ h,actual_initial p₁ _ h,←Prod.snd_sub,wave,sub_sub_sub_comm]
  exact (norm_snd_le _).trans ((norm_sub_le ..).trans
    ((add_le_add (tame pair.1 _ ht) (tame pair.2 _ ht)).trans (by rwa [← two_mul])))

lemma billable (bd : TreeVolume.Bounded r B A n)
    (rl : W+sizeR r B ≤ R) (b : (3*l+2)*W ≤ J₂*u₁)
    (sm₁ : Section3.total B A (labels hn hc) (side a pair) ≤ (n:ℝ))
    (mg : Y₁⁻¹ ≤ F*spread a t₀ pair*Section3.total B A (labels hn hc) (side a pair)) :
    Billable p₁ B L A R F Y₁ u₁ J₂ hn hc t₀ z₂ :=
  ⟨pair,g,fun ht => ⟨sm₁,mg,compact vc tame bd rl,relative vc l₀ rel c field ap g sm wn tame room b ht⟩⟩

end
end CoulombR3.Section3.Spread
