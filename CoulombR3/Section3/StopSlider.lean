import CoulombR3.Section3.StopContact
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

variable {a b : ℝ} {g : LocalEdge P}

lemma cont_slide (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {d : ℝ}
    (h : 0 ≤ d) :
    Continuous fun z : ℝ × ℝ => PrefixMass.mass μ (Icc z.2 (z.2+d)) z.1 := by
  have q (t a : ℝ) : PrefixMass.mass μ (Icc a (a+d)) t =
      μ.real (Iic (min t (a+d))) - μ.real (Iic (min t a)) := by
    have e : Iic t ∩ Ioc a (a+d) = Iic (min t (a+d)) \ Iic (min t a) := by
      ext; simp; grind
    unfold PrefixMass.mass
    rw [measureReal_congr (show Iic t ∩ Icc a (a+d) =ᵐ[μ] Iic t ∩ Ioc a (a+d) from
      EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc.symm),e,measureReal_sdiff
        (Iic_subset_Iic.mpr (min_le_min le_rfl (by linarith))) measurableSet_Iic]
  simp_rw [q]
  exact ((PrefixMass.cdf μ).comp (continuous_fst.min (continuous_snd.add continuous_const))).sub
    ((PrefixMass.cdf μ).comp (continuous_fst.min continuous_snd))

lemma cont_extra (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {d : ℝ}
    (h : 0 ≤ d) :
    Continuous fun z : ℝ × ℝ => PrefixMass.mass μ (Icc z.2 (z.2+d) ∩ Ioi 0) z.1 := by
  have u : (fun z : ℝ × ℝ => PrefixMass.mass μ (Icc z.2 (z.2+d) ∩ Ioi 0) z.1) =
      fun z => PrefixMass.mass (μ.restrict (Ioi 0)) (Icc z.2 (z.2+d)) z.1 := by
    funext z
    rw [PrefixMass.mass,PrefixMass.mass,Measure.real,Measure.real,
      Measure.restrict_apply' measurableSet_Ioi,inter_assoc]
  rw [u]
  exact cont_slide _ h

lemma mass_mono_prefix (μ : Measure ℝ) [IsFiniteMeasure μ]
    {E F : Set ℝ} (h : Iic s ∩ E ⊆ Iic s ∩ F) :
    PrefixMass.mass μ E s ≤ PrefixMass.mass μ F s := measureReal_mono h

lemma Track.larger (l : Track B A P) (p : LocalTestParams)
    {c : ℝ} (u : Iic s ∩ Icc a b ⊆ Iic s ∩ Icc a c) (m : intervalAt B p A e s a b) :
    intervalAt B p A e s a c := by
  let _ := (l.distribution e).finite
  refine ⟨m.1.trans (mass_mono_prefix _ u),m.2.trans (Finset.sum_le_sum ?_)⟩
  intro f _
  let _ : IsFiniteMeasure (f.dStar B.Tbar) := ⟨(f.dStar_finite l.zero).lt_top⟩
  apply mass_mono_prefix
  rw [←inter_assoc,←inter_assoc]
  exact inter_subset_inter u (Subset.refl _)

lemma Track.slide (l : Track B A P) (p : LocalTestParams) (hs : s ≤ B.T) :
    intervalHit B p A e s ↔ P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale ∧
      ∃ a ∈ Icc (-B.Tbar) B.T, intervalAt B p A e s a (a+P.N^(-p.nu)) := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,b,u,v,w,d,m⟩
    exact ⟨a,⟨u,v.trans w⟩,l.larger p
      (inter_subset_inter (Subset.refl _) (Icc_subset_Icc_right (by linarith))) m⟩
  rintro ⟨a,⟨u,v⟩,m⟩
  let D := P.N^(-p.nu)
  refine ⟨a,min B.T (a+D),u,le_min v (le_add_of_nonneg_right (Real.rpow_nonneg P.hN.le _)),
    min_le_left ..,by linarith [min_le_right B.T (a+D)],l.larger p ?_ m⟩
  exact fun x h => ⟨h.1,h.2.1,le_min (h.1.trans hs) h.2.2⟩

end
end CoulombR3.Section3.Stop
