import NewtonI.Stop.Conditions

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


open Pair Weights Passage
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
open PrefixMass
variable {Y : Type} [TopologicalSpace Y] {l r v : Y → ℝ}

lemma sliced (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {E : Set ℝ} (h : MeasurableSet E) (cl : Continuous l) (cr : Continuous r) (cv : Continuous v) :
    Continuous (fun y => mass μ (Icc (l y) (r y) ∩ E) (v y)) := by
  have eq (y : Y) : mass μ (Icc (l y) (r y) ∩ E) (v y) =
      mass μ E (min (v y) (r y)) - mass μ E (min (min (v y) (r y)) (l y)) := by
    have sub : Iic (min (min (v y) (r y)) (l y)) ∩ E ⊆ Iic (min (v y) (r y)) ∩ E :=
      inter_subset_inter (Iic_subset_Iic.mpr (min_le_left _ _)) (Subset.refl _)
    unfold mass
    rw [← measureReal_sdiff sub (measurableSet_Iic.inter h)]
    have w : Iic (v y) ∩ (Ioc (l y) (r y) ∩ E) =
        (Iic (min (v y) (r y)) ∩ E) \ (Iic (min (min (v y) (r y)) (l y)) ∩ E) := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,Set.mem_sdiff,le_min_iff]
      grind
    rw [←w]
    exact measureReal_congr (EventuallyEqSet.inter .rfl (EventuallyEqSet.inter Ioc_ae_eq_Icc.symm .rfl))
  simp_rw [eq]
  exact ((cont μ E).comp (cv.min cr)).sub ((cont μ E).comp ((cv.min cr).min cl))

lemma movingMass (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (cl : Continuous l) (cr : Continuous r) (cv : Continuous v) :
    Continuous (fun y => mass μ (Icc (l y) (r y)) (v y)) := by
  simpa only [inter_univ] using sliced μ MeasurableSet.univ cl cr cv

lemma windowM (P : Trial A) (e : Edge A.n)
    (cl : Continuous l) (cr : Continuous r) (cv : Continuous v) :
    Continuous (fun y => ((P.earlier (v y)).G.μ e).real (Icc (l y) (r y))) := by
  let := (P.G.extra e).ω.finite
  let := (P.G.extra e).ω.nonatomic
  let := (P.G.path e).raw.finite
  let := (P.G.path e).raw.nonatomic
  simp_rw [fun y => P.reweight e (v y) (show MeasurableSet (Icc (l y) (r y)) from measurableSet_Icc)]
  exact (movingMass _ cl cr (P.c_live.comp cv)).add
    (((P.c_correction e).comp cv).mul (movingMass _ cl cr (P.c_live.comp cv)))

lemma windowD (P : Trial A) (e : Edge A.n)
    (cl : Continuous l) (cr : Continuous r) (cv : Continuous v) :
    Continuous (fun y => (P.earlier (v y)).G.totalD e (Icc (l y) (r y))) := by
  change Continuous (fun y => ∑ f ∈ e.neighbors, (P.earlier (v y)).G.D f (Icc (l y) (r y)))
  apply continuous_finsetSum
  intro f _
  let := (P.G.path f).dStar.finite
  let := (P.G.path f).dStar.nonatomic
  have eq (y : Y) := truncation (P.G.path f).dStar ((P.earlier (v y)).G.path f).dStar
    (P.liveTime_mem _) (P.G.path f).dd rfl rfl
    (show MeasurableSet (Icc (l y) (r y) ∩ Ioi 0) from measurableSet_Icc.inter measurableSet_Ioi)
  convert sliced (P.G.path f).dStar.μ measurableSet_Ioi cl cr (P.c_live.comp cv) using 1
  funext y
  exact ((P.earlier (v y)).D_as_measure f measurableSet_Icc).trans (eq y)

end
end NewtonI.Stop


