import NewtonI.Stop.Scan

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

lemma small_index (P : Weights.Pulse) {k : ℕ} (h : (P.shell k).Nonempty) :
    k ∈ Finset.range (bins P.N) := by
  obtain ⟨u,_,up⟩ := h
  obtain ⟨j,hj,lo,_⟩ := P.exists_bin (P.scale_lower _ (P.clip_mem u))
    (P.scale_upper _ (P.clip_mem u))
  apply Finset.mem_range.mpr
  apply lt_of_le_of_lt _ (Finset.mem_range.mp hj)
  by_contra! bad
  have d : dyad k ≤ dyad j / 2 := by
    have w : dyad k ≤ dyad (j+1) :=
      inv_anti₀ (by positivity : 0 < (2:ℝ)^(j+1)) (pow_le_pow_right₀ (by norm_num) bad)
    simpa only [dyad,LocalEdge.dyadicScale,pow_succ,mul_inv,div_eq_mul_inv] using w
  exact lo.not_ge (up.trans d)

def encounters (P : Trial A) (L : LocalTestParams) (e f : Edge A.n) :=
  (∃ j ∈ Finset.range (bins (A.n:ℝ)), (A.n:ℝ)^L.lam ≤ P.G.wQ e j ∧
    (A.n:ℝ)^(1-L.rho)*dyad j^2 ≤ P.G.w f) ∨
  (∃ j ∈ Finset.range (bins (A.n:ℝ)), (A.n:ℝ)^(-L.a) ≤ P.G.DQ e j ∧
    (A.n:ℝ)^(1-L.rho)*dyad j^2 ≤ P.G.w f ∧ dyad j ≤ (A.n:ℝ)^(-L.sigma)) ∨
  ((A.n:ℝ)^(1-3*L.sigma) ≤ P.G.w f ∧ (A.n:ℝ)^(-L.a/2) ≤ P.G.star e ∧
    (A.n:ℝ)^(-(1/1000:ℝ)) ≤ P.G.R e) ∨
  ((A.n:ℝ)^(1-L.rhoStar)*P.G.Q e^2 ≤ P.G.w e ∧ (A.n:ℝ)^L.lamStar ≤ P.G.w f) ∨
  IntervalHit P L e

lemma hit_iff (P : Trial A) (e f : Edge A.n) :
    P.localHit e f ↔ encounters P P.L e f := by
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · refine ⟨?_,fun ⟨j,_,p⟩ => ⟨j,p⟩⟩
    rintro ⟨j,h,l⟩
    refine ⟨j,small_index (P.G.path e) ?_,h,l⟩
    by_contra! em
    rw [Local.Edges.wQ, Extra.mass,em,measureReal_empty] at h
    exact (Real.rpow_pos_of_pos P.nn _).not_ge h
  refine ⟨?_,fun ⟨j,_,p⟩ => ⟨j,p⟩⟩
  rintro ⟨j,h,l⟩
  refine ⟨j,small_index (P.G.path e) ?_,h,l⟩
  by_contra! em
  rw [Local.Edges.DQ,Extra.dmass,em,measureReal_empty] at h
  exact (Real.rpow_pos_of_pos P.nn _).not_ge h

namespace Known
variable (b : Known R q α₀)
include b
lemma hitWeight (f : Edge A.n) (y : ℝ) :
    Trip (fun x t => y ≤ ((R x).earlier t).G.w f) :=
  Trip.le (fun _ => continuous_const) (fun x => (R x).c_weight f)
    (fun _ => measurable_const) (fun _ => (b.earlier measurable_const).weight f)

lemma localPair (e f : Edge A.n) (L : LocalTestParams) :
    Trip (fun x t => encounters ((R x).earlier t) L e f) := by
  unfold encounters
  refine Trip.or (Trip.onSet (Finset.range (bins A.n)) ?_)
    (Trip.or (Trip.onSet (Finset.range (bins A.n)) ?_) (Trip.or ?_ (Trip.or ?_ (b.scan L e))))
  · intro j _
    refine Trip.and (Trip.le (fun _ => continuous_const) (fun x => (R x).c_shell_w e j)
      (fun _ => measurable_const) ?_) (b.hitWeight f _)
    intro t
    have v := b.earlier (measurable_const (a:=t))
    exact v.omega e (v.shell e j)
  · intro j _
    refine Trip.and (Trip.le (fun _ => continuous_const) (fun x => (R x).c_shell_d e j)
      (fun _ => measurable_const) ?_)
      ((b.hitWeight f _).and (Trip.constant (dyad j ≤ (A.n:ℝ)^(-L.sigma))))
    intro t
    have v := b.earlier (measurable_const (a:=t))
    exact v.star e (v.shell e j)
  · refine Trip.and (b.hitWeight f _) (Trip.and
      (Trip.le (fun _ => continuous_const) (fun x => (R x).c_dStar e MeasurableSet.univ)
        (fun _ => measurable_const) ?_) (Trip.le (fun _ => continuous_const)
        (fun x => (R x).c_spread e) (fun _ => measurable_const) ?_))
    · exact fun t => (b.earlier (measurable_const (a:=t))).star e (Section.fixed MeasurableSet.univ)
    exact fun t => (b.earlier (measurable_const (a:=t))).spread e
  refine Trip.and (Trip.le (fun x => continuous_const (y:=(A.n:ℝ)^(1-L.rhoStar)*(R x).G.Q e^2)) (fun x => (R x).c_weight e)
    ?_ (fun t => (b.earlier (measurable_const (a:=t))).weight e)) (b.hitWeight f _)
  exact fun _ => (measurable_const (a:=(A.n:ℝ)^(1-L.rhoStar))).mul ((b.scale e).pow_const 2)

lemma locals : Detect (fun x t => ((R x).earlier t).localClear) := by
  unfold localClear
  refine Detect.all fun e => Detect.all fun f => Detect.given fun _ => ?_
  apply Detect.congr (b.localPair e f q.test)
  intro x t
  have a : ((R x).earlier t).L = q.test := congrArg Settings.test (b.settings x)
  rw [hit_iff, a]
end Known

end
end NewtonI.Stop


