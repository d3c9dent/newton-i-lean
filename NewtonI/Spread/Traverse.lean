import NewtonI.Spread.Aligned

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}

open NewtonI.Speed (amp amp_one Drift)
variable [Short B]

def climb (bg : Background) : ℕ → ℝ
  | 0 => amp bg * 4
  | k+1 => amp bg * (climb bg k + 12)

lemma climb_nn (bg : Background) (k : ℕ) : 0 ≤ climb bg k := by
  have := zero_le_one.trans (amp_one bg)
  induction k <;> rw [climb] <;> positivity

lemma climb_mono (bg : Background) : Monotone (climb bg) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [climb]
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 12)).trans
    (le_mul_of_one_le_left (add_nonneg (climb_nn ..) (by norm_num)) (amp_one bg))

def Missing (t : Pass bg h₀ H) (W : ℝ) :=
  ∀ i : Core t.q t.J, lost t.q i.val → Tree.rad H (Seed.rate bg t.cut) ≤ W

namespace Aligned
variable (b : Aligned P tm B L z₀) (p : 0 ≤ W)
    (g : Drift P (subgraph t₁) W) (l : Missing t₁ W)
include b p g

lemma propagate (y : t₁.J.verts) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    errAt P (code t₁ y) (leg tm B L z₀ y) t ≤ amp bg *
      (errAt P (code t₁ y) (leg tm B L z₀ y) s + 4*W) := by
  have h := Coarse.Smooth.advance (leg tm B L z₀ y) b.field (g _ (code_mem t₁ y)) hs ht
  have r := b.end_time.trans (shortTime B)
  rw [show 2*(2*W) = 4*W by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (Coarse.err_nn ..) (by positivity)))
  apply Real.exp_le_exp.mpr
  rw [← b.matchA.2.2.1]
  exact mul_le_of_le_one_right (Restore.rate_nn A) (abs_le.mpr
    ⟨by linarith only [hs.2,ht.1,r],by linarith only [ht.2,hs.1,r]⟩)

include l

lemma traverse (u : t₁.J.verts) (hs : s ∈ P.P.J) :
    errAt P (code t₁ u) (leg tm B L z₀ u) s ≤ climb bg (height t₁ u) * W := by
  induction u using WellFounded.induction (measure (height t₁)).wf generalizing s with
  | h u ih =>
    by_cases e : u = t₁.entry
    · subst u
      refine (b.propagate p g _ b.born hs).trans_eq ?_
      have x := congrArg Prod.fst b.first
      have v := congrArg Prod.snd b.first
      simp only [vector] at x v
      simp only [errAt,Physical.Prefix.X,Physical.Prefix.V,x,v,sub_self,norm_zero,
        zero_add,height,dist_self,climb,mul_assoc]
    have d : 0 < height t₁ u := Nat.pos_of_ne_zero fun a =>
      e (t₁.twigs.connected.dist_eq_zero_iff.mp a).symm
    let y := prev t₁ u d
    have m : height t₁ y + 1 = height t₁ u := (treeParent_spec _ t₁.twigs t₁.entry u d).2
    obtain ⟨j,c,f⟩ := points t₁ u d
    have a := b.clocks j.val
    have h : max (z₀.1 j.val).1 0 ∈ P.P.J := ⟨le_max_right ..,max_le a.2 P.P.origin⟩
    have i := ih y (show height t₁ y < height t₁ u by omega) h
    have v : ‖(vector (leg tm B L z₀ u) (z₀.1 j.val).1 -
        vector (leg tm B L z₀ y) (z₀.1 j.val).1) - Restore.segment P (code t₁ u)
          (code t₁ y) (z₀.1 j.val).1‖ ≤ 2*W := by
      rw [b.adjacent u d c]
      have k := b.edge j
      rw [Tree.actual,c,f] at k
      refine k.trans ?_
      split
      next w => exact mul_le_mul_of_nonneg_left (l _ w) (by norm_num)
      positivity
    have k := Coarse.Smooth.along _ _ (shortTime B) b.field (b.clock j.val) v
    refine (b.propagate p g _ h hs).trans ?_
    rw [←m,climb,mul_assoc (Speed.amp bg)]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Speed.amp_one bg))
    linarith only [i,k]

lemma separation (u : t₁.J.verts) (hs : s ∈ Icc (-B.Tbar) P.P.s) :
    ‖sep P (code t₁ u) (leg tm B L z₀ u) s‖ ≤ climb bg (seedLimit bg)*W := by
  have c := (VelocityTest.path_short t₁.twigs t₁.entry u).trans_le (Route.inside_size b.bounded)
  have k := b.traverse p g l u (s:=max s 0) ⟨le_max_right ..,max_le hs.2 P.P.origin⟩
  have f := Coarse.Smooth.free_leg (leg tm B L z₀ u) b.field
    (show s ∈ B.interval from ⟨hs.1,hs.2.trans b.end_time⟩)
  have low : -1 ≤ s := (neg_le_neg (B.span.trans (shortTime B))).trans hs.1
  have j : |min s 0| ≤ 1 := abs_le.mpr ⟨le_min low (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let z := P.P.z (max s 0) (code t₁ u) - vector (leg tm B L z₀ u) (max s 0)
  rw [sep,f,phaseAt,norm_sub_rev,←Kick.cast_sub,Prod.norm_def]
  change max ‖z.1+min s 0 • z.2‖ ‖z.2‖ ≤ _
  change ‖z.1‖ + ‖z.2‖ ≤ _ at k
  refine le_trans (b:=‖z.1‖+‖z.2‖) ?_ (k.trans (mul_le_mul_of_nonneg_right
    (climb_mono bg (Nat.le_of_lt_succ c)) p))
  refine max_le ((norm_add_le ..).trans (add_le_add le_rfl ?_)) (le_add_of_nonneg_left (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) j
end Aligned

end
end NewtonI.Spread

