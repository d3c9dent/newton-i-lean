import NewtonI.Anchor.Equations
import CoulombR3.Section3.AnchorResponse

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)

def gap (Z₁ Z₂ : ℝ → Pair) (t : ℝ) := pos (Z₁ t)-pos (Z₂ t)
def delta (Z₁ Z₂ : ℝ → Pair) (t : ℝ) := speed (Z₁ t)-speed (Z₂ t)
def excess (B : NewtonBackground) (N : ℝ) (Z₁ Z₂ : ℝ → Pair) (t : ℝ) :=
  drift B N t (Z₁ t)-drift B N t (Z₂ t)

structure Held (B : NewtonBackground) (N Y s t : ℝ) (Z₁ Z₂ : ℝ → Pair) : Prop where
  cx : ContinuousOn (gap Z₁ Z₂) (uIcc s t)
  cv : ContinuousOn (delta Z₁ Z₂) (uIcc s t)
  cf : ContinuousOn (excess B N Z₁ Z₂) (uIcc s t)
  dx : ∀ u ∈ uIcc s t, ∀ v ∈ uIcc s t, gap Z₁ Z₂ v - gap Z₁ Z₂ u = ∫ r in u..v, delta Z₁ Z₂ r
  dv : ∀ v ∈ uIcc s t, ‖delta Z₁ Z₂ v - delta Z₁ Z₂ s - ∫ r in s..v, excess B N Z₁ Z₂ r‖ ≤ Y
  lip : ∀ v ∈ uIcc s t, ‖excess B N Z₁ Z₂ v‖ ≤ strength B N (Z₂ v) * ‖gap Z₁ Z₂ v‖

lemma run_c (p : 0 < N) (r : 0 < ρ) (fit : S ≤ B.T) (s : ℝ) (x : Pair) :
    ContinuousOn (run B N ρ s x) (Icc 0 S) := by
  rw [run,dite_eq_left (And.intro p r)]
  exact (Cut.path _ _ _ _).mono (fun _ h => Cut.inside (Icc_subset_Icc_right fit h))

lemma drift_cont' {I : Set ℝ} (h : ContinuousOn Z₁ I) (fit : I ⊆ Icc 0 B.T)
    (nz : ∀ u ∈ I, 0 < ‖sep (Z₁ u)‖) (N : ℝ) :
    ContinuousOn (fun t => drift B N t (Z₁ t)) I := by
  have k := h.fst.fst.sub h.snd.fst
  have f : ContinuousOn (fun t => pairForce N (sep (Z₁ t))) I :=
    (((k.norm.pow 3).inv₀ (fun t m => (pow_pos (nz _ m) 3).ne')).smul k).neg.const_smul N⁻¹
  have e {z : ℝ → R3} (c : ContinuousOn z I) :
      ContinuousOn (fun t => B.E t (z t)) I :=
    B.hE_cont.comp (continuousOn_id.prodMk c) (fun t m => ⟨fit m,trivial⟩)
  exact ((e h.fst.fst).prodMk (e h.snd.fst)).add (f.prodMk f.neg)

lemma holding (p : 0 < N) (r : 0 < ρ) (h : Approx B N S Y₀ Z₂)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (safe : ∀ u ∈ Icc 0 S, 2*ρ ≤ ‖sep (Z₂ u)‖)
    (near : ∀ u ∈ uIcc s t, ‖sep (run B N ρ s x u)-sep (Z₂ u)‖ ≤ ‖sep (Z₂ u)‖/2) :
    Held B N Y₀ s t (run B N ρ s x) Z₂ := by
  let U := run B N ρ s x
  have sub := uIcc_subset_Icc hs ht
  have sub' := sub.trans (Icc_subset_Icc_right h.fit)
  have ca := run_c p r h.fit s x
  have a : ContinuousOn U (uIcc s t) := ca.mono sub
  have b := h.c.mono sub
  have rad (u) (m : u ∈ uIcc s t) : ρ ≤ ‖sep (U u)‖ := by
    have q := near u m
    rw [norm_sub_rev] at q
    change ‖sep (Z₂ u)-sep (U u)‖ ≤ _ at q
    linarith only [q,safe u (sub m),norm_le_norm_sub_add (sep (Z₂ u)) (sep (U u))]
  have eq (u) (m : u ∈ uIcc s t) : Differential B (pairForce N) U u :=
    exact_run p r (sub' m) (rad u m)
  have v₁ := (speed_cont ca).mono sub
  have v₂ := (speed_cont h.c).mono sub
  have d₁ := drift_cont' a sub' (fun u m => r.trans_le (rad u m)) N
  have d₂ := (drift_cont h.c h.fit h.nz N).mono sub
  refine ⟨(a.fst.fst.prodMk a.snd.fst).sub (b.fst.fst.prodMk b.snd.fst),
    v₁.sub v₂,d₁.sub d₂,?_,?_,fun w m => drift_lip p (h.nz _ (sub m)) (near w m) _ _⟩
  · intro u hu v hv
    have q := Set.uIcc_subset_uIcc hu hv
    have l := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => pos (U t))
      (fun t m => (eq t (q m)).x₁.prodMk (eq t (q m)).x₂)
      ((v₁.mono q).intervalIntegrable)
    unfold gap delta
    rw [sub_sub_sub_comm, h.dx _ (sub hu) _ (sub hv),
      intervalIntegral.integral_sub ((v₁.mono q).intervalIntegrable)
      ((v₂.mono q).intervalIntegrable)]
    exact congrArg (fun o => o - ∫ w in u..v, speed (Z₂ w)) l.symm
  intro u hu
  have q := Set.uIcc_subset_uIcc (left_mem_uIcc (a:=s) (b:=t)) hu
  have k (v) (m : v ∈ uIcc s u) :
      HasDerivAt (fun t => speed (U t)) (drift B N v (U v)) v := by
    have l := eq v (q m)
    simpa only [speed,drift,pos,external,Prod.mk_add_mk,sub_eq_add_neg] using l.v₁.prodMk l.v₂
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt k ((d₁.mono q).intervalIntegrable)
  unfold delta excess
  rw [sub_sub_sub_comm,intervalIntegral.integral_sub ((d₁.mono q).intervalIntegrable)
    ((d₂.mono q).intervalIntegrable),l,sub_sub_sub_comm,sub_self,zero_sub,norm_neg]
  exact h.dv s hs u (sub hu)

end
end NewtonI.Anchor

