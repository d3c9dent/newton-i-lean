import NewtonI.Pins.TwoMeasure
import NewtonI.Pins.Newtime

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open CoulombR3.Section3.Pins
open scoped Classical

variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}

lemma newtime_finite (s : R.Stopped) (hd : R.deep e) :
    IsFiniteMeasure (R.newtimeMeasure s hd) := by
  have hvol : volume (R.traverse s hd) ≠ ∞ := by
    rw [traverse, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict (R.traverse s hd)) :=
    isFiniteMeasure_restrict.2 hvol
  unfold newtimeMeasure
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma newtime_support (s : R.Stopped) (hd : R.deep e) :
    (R.newtimeMeasure s hd).real (R.traverse s hd) =
      (R.newtimeMeasure s hd).real univ := by
  have htr : MeasurableSet (R.traverse s hd) := R.traverse_meas s hd
  simp [newtimeMeasure, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply htr, measureReal_restrict_apply_univ]

/-- Final replacement measure of `eq:newtime`. -/
def newtimeTarget (s : R.Stopped) (hd : R.deep e) : Measure ℝ :=
  ENNReal.ofReal (R.G.w e) • R.newtimeMeasure s hd

/-- Auxiliary replacement, scaled so that its total mass equals the original
edge weight. The final theorem uses `newtimeTarget`, not this measure. -/
def newtimeAux (s : R.Stopped) (hd : R.deep e) : Measure ℝ :=
  ENNReal.ofReal (R.G.w e / (R.newtimeMeasure s hd).real univ) •
    R.newtimeMeasure s hd

lemma newtime_mass_pos (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    0 < (R.newtimeMeasure s hd).real univ :=
  lt_of_lt_of_le (by norm_num) hm

lemma newtimeAux_mass (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    (R.newtimeAux s hd).real univ = R.G.w e := by
  have hpos := R.newtime_mass_pos s hd hm
  have hw : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hquot : 0 ≤ R.G.w e / (R.newtimeMeasure s hd).real univ :=
    div_nonneg hw hpos.le
  rw [newtimeAux, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hquot]
  field_simp [hpos.ne']

lemma newtimeAux_traverse (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    (R.newtimeAux s hd).real (R.traverse s hd) = R.G.w e := by
  have hpos := R.newtime_mass_pos s hd hm
  have hw : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hquot : 0 ≤ R.G.w e / (R.newtimeMeasure s hd).real univ :=
    div_nonneg hw hpos.le
  rw [newtimeAux, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hquot,
    R.newtime_support s hd]
  field_simp [hpos.ne']

lemma newtimeAux_le_target (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    R.newtimeAux s hd ≤ R.newtimeTarget s hd := by
  have hpos := R.newtime_mass_pos s hd hm
  have hw : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hle : R.G.w e / (R.newtimeMeasure s hd).real univ ≤ R.G.w e :=
    div_le_self hw hm
  refine Measure.le_iff.2 ?_
  intro t _
  unfold newtimeAux newtimeTarget
  rw [Measure.smul_apply, Measure.smul_apply]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _

lemma newtimeTarget_eq_smul_aux (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    R.newtimeTarget s hd =
      ENNReal.ofReal ((R.newtimeMeasure s hd).real univ) • R.newtimeAux s hd := by
  have hpos := R.newtime_mass_pos s hd hm
  have hw : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hquot : 0 ≤ R.G.w e / (R.newtimeMeasure s hd).real univ :=
    div_nonneg hw hpos.le
  unfold newtimeTarget newtimeAux
  rw [smul_smul, ← ENNReal.ofReal_mul hpos.le]
  congr 2
  field_simp [hpos.ne']

lemma newtimeTarget_finite (s : R.Stopped) (hd : R.deep e) :
    IsFiniteMeasure (R.newtimeTarget s hd) := by
  haveI := R.newtime_finite s hd
  unfold newtimeTarget
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma newtimeAux_finite (s : R.Stopped) (hd : R.deep e) :
    IsFiniteMeasure (R.newtimeAux s hd) := by
  haveI := R.newtime_finite s hd
  unfold newtimeAux
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Coordinate family that replaces one seed edge by the auxiliary measure. -/
def auxFamily (s : R.Stopped) (hd : R.deep e) : PairId A.n → Measure ℝ :=
  fun f => if f = key e then R.newtimeAux s hd else R.eventμ f

/-- Coordinate family that replaces one seed edge by the original newtime
measure, keeping the edge weight. -/
def targetFamily (s : R.Stopped) (hd : R.deep e) : PairId A.n → Measure ℝ :=
  fun f => if f = key e then R.newtimeTarget s hd else R.eventμ f

lemma auxFamily_same (s : R.Stopped) (hd : R.deep e) {f : PairId A.n}
    (hf : f ≠ key e) : R.auxFamily s hd f = R.eventμ f := by
  simp [auxFamily, hf]

lemma targetFamily_same (s : R.Stopped) (hd : R.deep e) {f : PairId A.n}
    (hf : f ≠ key e) : R.targetFamily s hd f = R.eventμ f := by
  simp [targetFamily, hf]

lemma auxFamily_mass (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    (R.auxFamily s hd (key e)).real univ = (R.eventμ (key e)).real univ := by
  simp only [auxFamily, ↓reduceIte]
  rw [R.newtimeAux_mass s hd hm, R.event_mass]
  simp [eventW, label, edge_key]

lemma auxFamily_traverse (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    (R.eventμ (key e)).real univ ≤
      40 * (R.auxFamily s hd (key e)).real (R.traverse s hd) := by
  have hw : (R.eventμ (key e)).real univ = R.G.w e := by
    rw [R.event_mass]
    simp [eventW, label, edge_key]
  have htr : (R.auxFamily s hd (key e)).real (R.traverse s hd) = R.G.w e := by
    simp only [auxFamily, ↓reduceIte]
    exact R.newtimeAux_traverse s hd hm
  rw [hw, htr]
  have : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  linarith

instance auxFamily_finite (s : R.Stopped) (hd : R.deep e) (f : PairId A.n) :
    IsFiniteMeasure (R.auxFamily s hd f) := by
  unfold auxFamily
  split
  · exact R.newtimeAux_finite s hd
  · exact R.event_finite f

instance targetFamily_finite (s : R.Stopped) (hd : R.deep e) (f : PairId A.n) :
    IsFiniteMeasure (R.targetFamily s hd f) := by
  unfold targetFamily
  split
  · exact R.newtimeTarget_finite s hd
  · exact R.event_finite f

/-- Scaling one coordinate scales the finite product by the same factor. -/
lemma pi_scale_coord {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (i : ι) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Measure.pi (fun j => if j = i then c • μ j else μ j) =
      c • Measure.pi μ := by
  have hfin : ∀ j, IsFiniteMeasure (if j = i then c • μ j else μ j) := fun j => by
    split
    · exact Measure.smul_finite _ hc
    · infer_instance
  haveI := hfin
  haveI : IsFiniteMeasure (Measure.pi μ) := inferInstance
  haveI : IsFiniteMeasure (c • Measure.pi μ) := Measure.smul_finite _ hc
  refine Measure.pi_eq ?_
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  have hprod :
      ∏ j, (if j = i then c • μ j else μ j) (s j) =
        c * ∏ j, μ j (s j) := by
    classical
    have hleft :
        ∏ j, (if j = i then c • μ j else μ j) (s j) =
          (c • μ i) (s i) *
            ∏ j ∈ Finset.univ.erase i, μ j (s j) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => (if j = i then c • μ j else μ j) (s j)) (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    have hright :
        ∏ j, μ j (s j) =
          μ i (s i) * ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => μ j (s j))
        (Finset.mem_univ i)).symm
    rw [hleft, hright, smul_apply, smul_eq_mul, mul_assoc]
  rw [hprod]
  simp [smul_eq_mul]

lemma timeProduct_target_eq {H : (Complete A.n).Subgraph}
    (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ)
    (he : key e ∈ H.edgeSet) :
    timeProduct (R.targetFamily s hd) H =
      ENNReal.ofReal ((R.newtimeMeasure s hd).real univ) •
        timeProduct (R.auxFamily s hd) H := by
  have hpos := R.newtime_mass_pos s hd hm
  have hfam : along H (R.targetFamily s hd) =
      fun f => if f = key e then
        ENNReal.ofReal ((R.newtimeMeasure s hd).real univ) •
          along H (R.auxFamily s hd) f
      else along H (R.auxFamily s hd) f := by
    funext f
    by_cases hf : f = key e
    · subst hf
      have ht : R.targetFamily s hd (key e) = R.newtimeTarget s hd := by
        simp [targetFamily]
      have ha : R.auxFamily s hd (key e) = R.newtimeAux s hd := by
        simp [auxFamily]
      simp [along, he, ht, ha, R.newtimeTarget_eq_smul_aux s hd hm]
    · have ht := R.targetFamily_same s hd hf
      have ha := R.auxFamily_same s hd hf
      simp [along, ht, ha, hf]
  unfold timeProduct
  rw [hfam]
  exact pi_scale_coord (along H (R.auxFamily s hd)) (key e)
    (ENNReal.ofReal ((R.newtimeMeasure s hd).real univ)) ENNReal.ofReal_ne_top

lemma timeProduct_aux_le_target {H : (Complete A.n).Subgraph}
    (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ)
    (he : key e ∈ H.edgeSet) :
    timeProduct (R.auxFamily s hd) H ≤ timeProduct (R.targetFamily s hd) H := by
  rw [R.timeProduct_target_eq s hd hm he]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((R.newtimeMeasure s hd).real univ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hm
  refine Measure.le_iff.2 ?_
  intro t _
  rw [Measure.smul_apply]
  exact le_mul_of_one_le_left (by positivity) h1

lemma timeProduct_aux_real_le_target {H : (Complete A.n).Subgraph}
    (s : R.Stopped) (hd : R.deep e)
    (hm : 1 ≤ (R.newtimeMeasure s hd).real univ)
    (he : key e ∈ H.edgeSet) (T : Set (PairId A.n → ℝ)) :
    (timeProduct (R.auxFamily s hd) H).real T ≤
      (timeProduct (R.targetFamily s hd) H).real T :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (R.timeProduct_aux_le_target s hd hm he T)

end
end NewtonI.Physical.Trial
