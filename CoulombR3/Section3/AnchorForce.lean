import CoulombR3.Section3.SpreadTheorem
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

abbrev Pair := PhasePoint × PhasePoint

def sep (z : Pair) := z.1.1 - z.2.1
def pairForce (N : ℝ) (x : R3) := N⁻¹ • coulombK x

structure Cut (N ρ : ℝ) where
  force : R3 → R3
  K : ℝ≥0
  lip : LipschitzWith K force
  ok : ∀ x, ρ ≤ ‖x‖ → force x = pairForce N x

def truncate (pn : 0 < N) (p : 0 < ρ) : Cut N ρ := by
  let H := secantKernel 2 N ρ ρ
  have l : 0 ≤ H := by unfold H secantKernel; positivity
  have v : LipschitzOnWith ⟨H,l⟩ (pairForce N) {x | ρ ≤ ‖x‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    change ρ ≤ ‖x‖ at hx
    change ρ ≤ ‖y‖ at hy
    rw [dist_eq_norm,dist_eq_norm,pairForce,pairForce,← smul_sub]
    refine (norm_coulombK_sub_le pn (norm_pos_iff.mp (p.trans_le hx))
      (norm_pos_iff.mp (p.trans_le hy))).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change _ ≤ H
    unfold H secantKernel
    gcongr
  let F := v.extend_finite_dimension.choose
  have h := v.extend_finite_dimension.choose_spec
  exact ⟨F,_,h.1,fun _ m => (h.2 m).symm⟩

def clock (B : ExtendedBackground) (t : ℝ) := min B.T (max 0 t)
lemma clock_mem (B : ExtendedBackground) (t : ℝ) : clock B t ∈ Icc 0 B.T :=
  ⟨le_min B.hT.le (le_max_left ..),min_le_left ..⟩
lemma clock_eq (h : t ∈ Icc 0 B.T) : clock B t = t :=
  by rw [clock,max_eq_right h.1,min_eq_right h.2]
lemma clock_cont (B : ExtendedBackground) : Continuous (clock B) :=
  continuous_const.min (continuous_const.max continuous_id)

def dyn (B : ExtendedBackground) (f : R3 → R3) (t : ℝ) (z : Pair) : Pair :=
  ((z.1.2, B.E (clock B t) z.1.1 + f (sep z)), (z.2.2, B.E (clock B t) z.2.1 - f (sep z)))

namespace Cut
variable (F : Cut N ρ)
def lipC (B : ExtendedBackground) := max 1 (B.L0 + 2*(F.K:ℝ))

lemma nonneg (B : ExtendedBackground) : 0 ≤ F.lipC B := zero_le_one.trans (le_max_left ..)

lemma cont (B : ExtendedBackground) : Continuous (fun p : ℝ × Pair => dyn B F.force p.1 p.2) := by
  have e : Continuous (fun p : ℝ × R3 => B.E (clock B p.1) p.2) :=
    B.hE_cont.comp_continuous ((clock_cont B).comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨clock_mem B _,trivial⟩)
  have h : Continuous (fun p : ℝ × Pair => F.force (sep p.2)) :=
    F.lip.continuous.comp (continuous_snd.fst.fst.sub continuous_snd.snd.fst)
  exact (continuous_snd.fst.snd.prodMk
    ((e.comp (continuous_fst.prodMk continuous_snd.fst.fst)).add h)).prodMk
    (continuous_snd.snd.snd.prodMk ((e.comp (continuous_fst.prodMk continuous_snd.snd.fst)).sub h))

lemma bound (B : ExtendedBackground) (t : ℝ) (x y : Pair) :
    ‖dyn B F.force t x - dyn B F.force t y‖ ≤ F.lipC B * ‖x-y‖ := by
  have l := (norm_fst_le (x-y))
  have r := (norm_snd_le (x-y))
  have h : ‖sep x - sep y‖ ≤ 2*‖x-y‖ := by
    rw [sep,sep,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_fst_le _).trans l) ((norm_fst_le _).trans r))
  have m := (F.lip.norm_sub_le (sep x) (sep y)).trans
    (mul_le_mul_of_nonneg_left h F.K.coe_nonneg)
  have v := le_mul_of_one_le_left (norm_nonneg (x-y)) (show 1 ≤ F.lipC B from le_max_left ..)
  have p := mul_le_mul_of_nonneg_right (show B.L0+2*(F.K:ℝ) ≤ F.lipC B from le_max_right ..)
    (norm_nonneg (x-y))
  have a := (B.hE_lip_global (clock B t) x.1.1 y.1.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans l) B.hL0)
  have b := (B.hE_lip_global (clock B t) x.2.1 y.2.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans r) B.hL0)
  simp only [dyn,Prod.mk_sub_mk,Prod.norm_def,max_le_iff] at *
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact v.1.2
  · rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (by linarith only [a,p,m])
  · exact v.2.2
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith only [b,p,m])
end Cut

end
end CoulombR3.Section3.Anchor
