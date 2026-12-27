import NewtonI.Spread.Discrepancy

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
open NewtonI.Physical.PinLedger
variable {w₀ : t₁.J.verts × t₁.J.verts}

variable (b : Aligned P tm B L z₀) (play : Playback P bg (decode t₁) t₁.q.order.moves)
  (g : loose t₁ w₀) (eq : project t₁.q t₀ = observedTimes z₀.1)

def Tame (P : Trial A) (tm : Timer t₁) (B : Coarse.Kit) (L : RoughSpatialField)
    (z₀ : TreeVolume.Config (Ed t₁.q)) (W : ℝ) :=
  ∀ y, ∀ t ∈ Icc (-B.Tbar) P.P.s, ‖deviation P tm B L z₀ y t‖ ≤ W

variable (wn : 0 ≤ W) (tame : Tame P tm B L z₀ W)
    (room : BridgeRoom P t₁ w₀ (W*spread t₁ t₀ w₀))
  {u₁ J₂ F₁ Y₁ : ℝ}

include b play g eq wn tame room
theorem closespread (ht : t₀ (side t₁ w₀) ∈ Icc (-B.Tbar) P.P.s) :
    ‖(deviation P tm B L z₀ w₀.1 (t₀ (side t₁ w₀))).1 -
      (deviation P tm B L z₀ w₀.2 (t₀ (side t₁ w₀))).1‖ ≤
      (3*((seedLimit bg : ℝ)+1)+2)*W*spread t₁ t₀ w₀ := by
  let f (y : t₁.J.verts) (s : ℝ) := (deviation P tm B L z₀ y s).1
  let t := t₀ (side t₁ w₀)
  let r := W*spread t₁ t₀ w₀
  have bn : 0 ≤ r := mul_nonneg wn (width_nn ..)
  have d (y : t₁.J.verts) (s : ℝ) (hs : s ∈ Icc (-B.Tbar) P.P.s)
      (m : |t-s| ≤ spread t₁ t₀ w₀) : ‖f y t - f y s‖ ≤ r :=
    (sliding (Y₀:=leg tm B L z₀ y) (i₀:=code t₁ y) b.end_time b.field (tame y) hs ht).trans
        (mul_le_mul_of_nonneg_left m wn)
  have r₁ : ∀ y z, s(y,z) ∈ (treePath _ t₁.twigs w₀.1 w₀.2).edges →
      ‖f y t - f z t‖ ≤ r+r+r := by
    refine orient_step (f:=fun y => f y t) (o:=t₁.entry) (tree:=t₁.twigs)
      (u:=w₀.1) (v:=w₀.2) ?_
    intro y h m
    obtain ⟨s,hs,i,e⟩ := discrepancy_at b play g eq room bn y h m
    exact step_close (d y s hs i) (d _ s hs i) ((norm_fst_le _).trans e)
  have u := cable _ _ r₁
  rw [treePath_length] at u
  have lt : (↑((twig t₁.q t₁.J).dist w₀.1 w₀.2) : ℝ) ≤ (seedLimit bg:ℝ)+1 :=
    by exact_mod_cast (path_short t₁.twigs w₀.1 w₀.2).le.trans (Route.inside_size b.bounded)
  refine u.trans ((mul_le_mul_of_nonneg_right lt (by positivity : 0 ≤ r+r+r)).trans ?_)
  rw [mul_assoc,show W * spread t₁ t₀ w₀ = r from rfl]
  linarith

lemma relative (h₀ : (3*((seedLimit bg:ℝ)+1)+2)*W ≤ J₂*u₁)
    (ht : t₀ (side t₁ w₀) ∈ Icc (-B.Tbar) P.P.s) :
    (actualLayout (seat tm)).Close w₀.1 w₀.2 B L J₂ u₁ (spread t₁ t₀ w₀)
      (focus t₁.J z₀) (t₀ (side t₁ w₀)) (wave P t₁ w₀ (t₀ (side t₁ w₀))) := by
  have h : t₀ (side t₁ w₀) ∈ B.interval := Icc_subset_Icc_right b.end_time ht
  have v : 2*W ≤ J₂*u₁ :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) wn) h₀
  constructor
  · rw [at_leg _ h,at_leg _ h,wave_eq,←Prod.fst_sub,sub_sub_sub_comm]
    refine (closespread b play g eq wn tame room ht).trans ?_
    rw [mul_right_comm J₂]
    exact mul_le_mul_of_nonneg_right h₀ (width_nn ..)
  rw [at_leg _ h,at_leg _ h,wave_eq,←Prod.snd_sub,sub_sub_sub_comm]
  exact (norm_snd_le _).trans ((norm_sub_le ..).trans
    ((add_le_add (tame w₀.1 _ ht) (tame w₀.2 _ ht)).trans (by rwa [← two_mul])))

omit b play g eq wn room in
lemma compact (l : W+A.M ≤ R) :
    (actualLayout (seat tm)).initial B L (focus t₁.J z₀) ∈ boxPhase R t₁.J.verts := by
  intro y
  have m := tame y 0 ⟨B.zero.1,P.P.origin⟩
  rw [deviation,sep,←at_leg _ B.zero,NewtonI.Lag.move_at B.zero,(L.flow B.zero _).initial B.zero] at m
  have e : phaseAt P (code t₁ y) 0 = P.P.x (code t₁ y) := by
    simp [phaseAt,castPin,P.P.regular.initial]
  rw [e] at m
  have z := (norm_le_norm_sub_add ..).trans ((add_le_add m (P.init.compact _)).trans l)
  exact CoulombR3.Section3.Lag.box_mem.mpr ⟨(norm_fst_le _).trans z,(norm_snd_le _).trans z⟩


end
end NewtonI.Spread
