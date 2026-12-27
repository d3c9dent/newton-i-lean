import CoulombR3.Section3.AnchorForce
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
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
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}


private theorem pair_smul_aux (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

local instance (priority := high) smulPhase : ContinuousSMul ℝ PhasePoint := pair_smul_aux _
local instance (priority := high) smulPair : ContinuousSMul ℝ Pair := pair_smul_aux _

variable {x y : Pair} {X : ℝ → Pair}

namespace Cut
variable (F : Cut N ρ)

def wide (B : ExtendedBackground) := Icc (-1:ℝ) (B.T+1)

lemma pad (h : t ∈ Icc 0 B.T) : wide B ∈ 𝓝 t := Icc_mem_nhds (by linarith [h.1]) (by linarith [h.2])
lemma inside (h : t ∈ Icc 0 B.T) : t ∈ wide B := mem_of_mem_nhds (pad h)

lemma along (B : ExtendedBackground) (h : ContinuousOn X (wide B)) :
    ContinuousOn (fun t => dyn B F.force t (X t)) (wide B) :=
  (F.cont B).comp_continuousOn (continuousOn_id.prodMk h)

lemma integral (B : ExtendedBackground) (X : ℝ → Pair) (h : ContinuousOn X (wide B)) :
    IntegrableOn (fun t => dyn B F.force t (X t)) (wide B) := (F.along B h).integrableOn_Icc

def flow (B : ExtendedBackground) (s : ℝ) :
    RoughIntegralFlow (-1) (B.T+1) (clock B s) (dyn B F.force) :=
  RoughIntegralFlow.construct (inside (clock_mem B s)) (F.nonneg B) _ (F.integral B)
    (fun t _ => F.bound B t)

def solve (B : ExtendedBackground) (s : ℝ) (x : Pair) := (F.flow B s).atPhase x

lemma initial (B : ExtendedBackground) (s : ℝ) (x : Pair) :
    F.solve B s x (clock B s) = x := (F.flow B s).initial (inside (clock_mem B s)) x

lemma path (B : ExtendedBackground) (s : ℝ) (x : Pair) : ContinuousOn (F.solve B s x) (wide B) :=
  (F.flow B s).continuousOn x

lemma deriv (s : ℝ) (x : Pair) (h : t ∈ Icc 0 B.T) :
    HasDerivAt (F.solve B s x) (dyn B F.force t (F.solve B s x t)) t := by
  have i := inside (clock_mem B s)
  have c := F.along B (F.path B s x)
  have j : t ∈ Ioo (-1:ℝ) (B.T+1) := ⟨by linarith [h.1],by linarith [h.2]⟩
  have d := intervalIntegral.integral_hasDerivAt_right
    ((c.mono (uIcc_subset_Icc i (inside h))).intervalIntegrable)
    ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t j)
    (c.continuousAt (pad h))
  apply (d.const_add x).congr_of_eventuallyEq
  filter_upwards [pad h] with y hy
  exact (F.flow B s).equation x y hy

lemma compare (B : ExtendedBackground) (s u t : ℝ) (x y : Pair) :
    ‖F.solve B s x (clock B t) - F.solve B u y (clock B t)‖ ≤
      ‖x - F.solve B u y (clock B s)‖ * Real.exp (F.lipC B) := by
  have i := inside (clock_mem B s)
  have j := inside (clock_mem B t)
  have eq := (F.flow B u).restart (F.flow B s) (inside (clock_mem B u)) i (F.nonneg B)
    (F.integral B) (fun t _ => F.bound B t) y j
  have h := (F.flow B s).phase_lipschitz i (F.nonneg B) (F.integral B) (fun t _ => F.bound B t)
    x (F.solve B u y (clock B s)) _ j
  unfold solve at *
  rw [eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (F.nonneg B) ?_)) (norm_nonneg _))
  have a := clock_mem B t
  have b := clock_mem B s
  exact abs_le.mpr ⟨by linarith [a.1,b.2,B.hT_le_one],by linarith [a.2,b.1,B.hT_le_one]⟩

lemma joint (B : ExtendedBackground) :
    Continuous (fun p : (ℝ × Pair) × ℝ => F.solve B p.1.1 p.1.2 (clock B p.2)) := by
  have path (s : ℝ) (x : Pair) : Continuous fun t => F.solve B s x (clock B t) :=
    (F.path B s x).comp_continuous (clock_cont B) (fun t => inside (clock_mem B t))
  rw [continuous_iff_continuousAt]
  intro p
  let g := F.solve B p.1.1 p.1.2
  have c : Continuous (fun q : (ℝ × Pair) × ℝ =>
      ‖q.1.2 - g (clock B q.1.1)‖ * Real.exp (F.lipC B)) :=
    (continuous_fst.snd.sub ((path _ _).comp continuous_fst.fst)).norm.mul continuous_const
  have z : Tendsto (fun q : (ℝ × Pair) × ℝ =>
      ‖q.1.2 - g (clock B q.1.1)‖ * Real.exp (F.lipC B)) (𝓝 p) (𝓝 0) := by
    simpa only [g,F.initial,sub_self,norm_zero,zero_mul] using c.tendsto p
  have h := squeeze_zero_norm
    (fun q : (ℝ × Pair) × ℝ => F.compare B q.1.1 p.1.1 q.2 q.1.2 p.1.2) z
  have v := h.add (((path p.1.1 p.1.2).comp continuous_snd).tendsto p)
  simpa only [ContinuousAt,Function.comp_apply,sub_add_cancel,zero_add] using v
end Cut

end
end CoulombR3.Section3.Anchor
