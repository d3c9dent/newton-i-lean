import NewtonI.Start.Small
import NewtonI.Selection.Binary

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

open NewtonI.Particles Physical Physical.Trial Weights Timing
variable {U : Cover.Family} {P : Trial U} {e₀ f₀ : Edge U.n}
  {i j : Fin U.n} {l : PairId U.n} {S : Ranks}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

lemma first_stamp (D : Weights.Density t r) (hr : 0 < r) (h : t = 0)
    (T N : ℝ) (i : ℕ) : D.block T N (i+1) = if i = 0 then D.mass else 0 := by
  subst t
  have z : volume (blockTrunc T N 0 (i+1)) = 0 :=
    measure_mono_null inter_subset_right (by simp)
  rw [Weights.Density.block,Measure.restrict_eq_zero.mpr z,integral_zero_measure,D.total le_rfl hr]
  simp [Weights.Density.pos]

lemma stamp_at_start (h : P.P.s = 0) :
    P.partW = initialStamps P.eventW := by
  funext i j
  exact first_stamp (P.G.extra (P.label i)).ω (P.G.path _).dd h U.T P.N j.val

lemma mass_origin (D : Weights.Density t r) (hr : 0 < r) (h : t = 0) : D.mass = D.init := by
  subst t
  rw [D.total le_rfl hr,Weights.Density.pos,intervalIntegral.integral_same,add_zero]

lemma raw_start (h : P.P.s = 0) (e : Edge U.n) :
    P.G.w e = (P.G.path e).start/(P.G.path e).Z := by
  have k : (P.G.extra e).ω.μ = (P.G.path e).raw.μ :=
    Weights.Pulse.physical_zero (P.P.pulse e.ne) P.q.c P.q.D _ (P.P.matching_card P.init e) (P.P.profile P.init e) h
  change (P.G.extra e).ω.μ.real univ = _
  rw [k]
  let a := P.G.path e
  have z : a.s = 0 := h
  change a.raw.mass = a.raw.init
  exact mass_origin a.raw a.dd z

lemma speed_key (P : Trial U) (e : Edge U.n) :
    scale P.N P.P.x (key e) = P.G.Q e := by
  change FreePin.q P.N ‖(P.P.x e.l).1 - (P.P.x e.r).1‖
    ‖(P.P.x e.l).2 - (P.P.x e.r).2‖ = (P.P.pulse e.ne).Q
  rw [P.P.pulseQ]
  simp only [FreePin.q,Particles.speedScale,Pair.q,Real.sqrt_inv]
  rfl

lemma physical_w (h : P.P.s = 0) (r : Regular F P.P.x) (e : Edge U.n) :
    P.G.w e = W F P.N P.P.a.A₀ P.P.x (key e) := by
  rw [raw_start h]
  change P.N⁻¹/((P.P.r e.l e.r 0)^2 * (P.G.Q e)^2) / (P.P.a.A₀*Real.log P.N) =
    weight F P.N P.P.a.A₀ (P.P.x e.l - P.P.x e.r)
  rw [←speed_key,weight,energy,indicator_of_mem (difference (r.1 e.l) (r.1 e.r)),Y]
  change P.N⁻¹ / (‖P.P.y e.l e.r 0‖^2 * (scale P.N P.P.x (key e))^2) / _ = _
  rw [P.P.y_zero]
  change P.N⁻¹ / (‖(P.P.x e.l - P.P.x e.r).1‖^2 * (Q P.N (P.P.x e.l - P.P.x e.r))^2) / _ =
    (P.P.a.A₀*‖(P.P.x e.l - P.P.x e.r).1‖^2*(Q P.N (P.P.x e.l - P.P.x e.r))^2)⁻¹ / _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma event_eq (h : P.P.s = 0) (r : Regular F P.P.x) (ne : ¬l.IsDiag) :
    P.eventW l = W F P.N P.P.a.A₀ P.P.x l :=
  (physical_w h r (P.label l)).trans (congrArg _ (edge_spec P.thre ne))

lemma set_at_start (P : Trial U) (ν : ℝ) :
    P.marked ν = special P.N ν P.P.x := by
  ext l
  simp only [marked,special,Finset.mem_filter,Finset.mem_univ,true_and,
    SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_top,Set.mem_compl_iff,Sym2.mem_diagSet,neg_div]
  refine and_congr_right fun h => ?_
  have u := speed_key P (P.label l)
  rw [show key (P.label l) = l from edge_spec P.thre h] at u
  rw [u]

end
end NewtonI.Start

