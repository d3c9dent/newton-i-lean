import CoulombR3.Section3.AnchorApprox
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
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

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {Z₁ Z₂ : ℝ → Pair} {I₁ : Set ℝ} {z₁ : R3} {Δ : ℝ}

lemma drift_cont (h : ContinuousOn Z₁ (Icc 0 S)) (fit : S ≤ B.T)
    (nz : ∀ u ∈ Icc 0 S, 0 < ‖sep (Z₁ u)‖) (N : ℝ) :
    ContinuousOn (fun t => drift B N t (Z₁ t)) (Icc 0 S) := by
  have k := h.fst.fst.sub h.snd.fst
  have f : ContinuousOn (fun t => pairForce N (sep (Z₁ t))) (Icc 0 S) :=
    (((k.norm.pow 3).inv₀ (fun t m => (pow_pos (nz _ m) 3).ne')).smul k).const_smul N⁻¹
  have e {z : ℝ → R3} (c : ContinuousOn z (Icc 0 S)) :
      ContinuousOn (fun t => B.E t (z t)) (Icc 0 S) :=
    B.hE_cont.comp (continuousOn_id.prodMk c) (fun t m => ⟨⟨m.1,m.2.trans fit⟩,trivial⟩)
  exact ((e h.fst.fst).prodMk (e h.snd.fst)).add (f.prodMk f.neg)

lemma speed_cont (h : ContinuousOn Z₁ (Icc 0 S)) :
    ContinuousOn (fun t => speed (Z₁ t)) (Icc 0 S) := h.fst.snd.prodMk h.snd.snd

lemma run_approx (x₀ : Init N R x) (fit : S ≤ B.T) (hs : s ∈ Icc 0 S) :
    Approx B N S 0 (run B N R s x) := by
  let Z := run B N R s x
  have sub : Icc 0 S ⊆ Icc 0 B.T := Icc_subset_Icc_right fit
  have d (t) (h : t ∈ Icc 0 S) : Differential B N Z t := exact_run x₀ (sub hs) (sub h)
  have c : ContinuousOn Z (Icc 0 S) := by
    simp only [Z,run,dite_eq_left x₀.pn]
    exact (Cut.path _ _ _ _).mono (fun _ h => Cut.inside (sub h))
  have nz (t) (h : t ∈ Icc 0 S) : 0 < ‖sep (Z t)‖ :=
    (th_pos B x₀.pn R).trans (stay x₀ (sub hs) _ (sub h))
  refine ⟨c,fit,nz,?_,?_⟩
  · intro u hu v hv
    have p := uIcc_subset_Icc hu hv
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => pos (Z t))
      (fun t h => (d t (p h)).x₁.prodMk (d t (p h)).x₂)
      ((speed_cont c).mono p).intervalIntegrable).symm
  intro u hu v hv
  have p := uIcc_subset_Icc hu hv
  have a (t) (m : t ∈ uIcc u v) :
      HasDerivAt (fun t => speed (Z t)) (drift B N t (Z t)) t := by
    have l := d t (p m)
    simpa only [speed,drift,pos,external,Prod.mk_add_mk,sub_eq_add_neg] using l.v₁.prodMk l.v₂
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt a
    ((drift_cont c fit nz N).mono p).intervalIntegrable
  change ‖speed (Z v) - speed (Z u) - ∫ w in u..v, drift B N w (Z w)‖ ≤ 0
  rw [k,sub_self,norm_zero]

namespace Approx
variable (h₁ : Approx B N S Y₀ Z₁)
include h₁
lemma translated (l : R3) : Approx B N S (Y₀+B.L0*‖l‖) (fun t => slide l (Z₁ t)) := by
  have c : ContinuousOn (fun t => slide l (Z₁ t)) (Icc 0 S) :=
    ((h₁.c.fst.fst.add continuousOn_const).prodMk h₁.c.fst.snd).prodMk
      ((h₁.c.snd.fst.add continuousOn_const).prodMk h₁.c.snd.snd)
  have nz : ∀ t ∈ Icc 0 S, 0 < ‖sep (slide l (Z₁ t))‖ := by simp only [translate]; exact h₁.nz
  refine ⟨c,h₁.fit,nz,?_,?_⟩
  · intro u hu v hv
    simp only [slide,pos,speed,Prod.mk_sub_mk,add_sub_add_right_eq_sub]
    exact h₁.dx u hu v hv
  intro u hu v hv
  have sub := uIcc_subset_Icc hu hv
  have a := ((drift_cont c h₁.fit nz N).mono sub).intervalIntegrable (μ:=volume)
  have b := ((drift_cont h₁.c h₁.fit h₁.nz N).mono sub).intervalIntegrable (μ:=volume)
  have h : ‖∫ w in u..v, (drift B N w (Z₁ w)-drift B N w (slide l (Z₁ w)))‖ ≤ B.L0*‖l‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B.L0*‖l‖) ?_).trans
      (mul_le_of_le_one_right (mul_nonneg B.hL0 (norm_nonneg _))
        (duration (Icc_subset_Icc_right h₁.fit hu) (Icc_subset_Icc_right h₁.fit hv)))
    intro t _
    rw [drift,drift,translate,add_sub_add_right_eq_sub,norm_sub_rev]
    exact (external_lip ..).trans (mul_le_mul_of_nonneg_left
      ((pos_dist ..).trans (slide_dist _ _)) B.hL0)
  rw [intervalIntegral.integral_sub b a] at h
  have g := (norm_add_le ..).trans (add_le_add (h₁.dv u hu v hv) h)
  rw [sub_add_sub_cancel] at g
  exact g
end Approx

end
end CoulombR3.Section3.Anchor
