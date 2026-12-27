import NewtonI.Coordinates.Twin

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {b : ℝ}
lemma solve_trim (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a ≤ b)
    (X : Orbit.Path a (Op E)) (Y : Orbit.Path b (Op E))
    (same : ∀ t : Seg a, X t = Y ⟨t, t.property.1, t.property.2.trans ab⟩)
    (u : E) (t : Seg a) :
    solve ha X u t = solve hb Y u ⟨t,t.property.1,t.property.2.trans ab⟩ := by
  let j : Seg a → Seg b := fun r => ⟨r,r.property.1,r.property.2.trans ab⟩
  let p : Orbit.Path a E := ⟨fun r => solve hb Y u (j r),
    (solve hb Y u).continuous.comp (by unfold j; fun_prop)⟩
  suffices solve ha X u = p from congrArg (fun z : Orbit.Path a E => z t) this
  apply (inverse ha X).injective
  have v : inverse ha X (solve ha X u) = Orbit.const _ u := (inverse ha X).apply_symm_apply _
  rw [v,inverse_val,eq_sub_iff_add_eq]
  apply ContinuousMap.ext
  intro r
  have y := congrArg (fun z : Orbit.Path b E => z (j r)) (solve_eq hb Y u)
  change u + volumePrim ha (app X p) r = solve hb Y u (j r)
  rw [y,vol_apply,ContinuousMap.add_apply,const_at,vol_apply]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le r.property.1
  intro s hs
  have es : s ∈ Icc 0 a := ⟨hs.1.le,hs.2.le.trans r.property.2⟩
  have fs : s ∈ Icc 0 b := ⟨es.1,es.2.trans ab⟩
  rw [at_curve _ _ es,at_curve _ _ fs]
  change X ⟨s,es⟩ (p ⟨s,es⟩) = Y ⟨s,fs⟩ _
  rw [same]
  rfl

variable {W : Set (Fin n)} {x y : State n}
lemma trim_det (L : Layout W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ab : a ≤ b) (f : L.Fits a) (hn : 0 < (n:ℝ))
    (x₁ : x ∈ domain a) (y₁ : y ∈ domain a) (x₂ : x ∈ domain b) (y₂ : y ∈ domain b) :
    (L.matrix ha (coeff a hn x₁ y₁)).det = (L.matrix hb (coeff b hn x₂ y₂)).det := by
  have h : L.Fits b := fun i => (f i).trans ab
  congr 1
  apply ContinuousLinearMap.ext
  intro u
  funext i
  simp only [Layout.matrix,ContinuousLinearMap.comp_apply,L.read ha f,L.read hb h]
  congr 1
  exact solve_trim ha hb ab _ _ (by intro t; rw [coeff_val,coeff_val]) _ _

def horizon (L : Layout W) : ℝ :=
  let s := insert 0 (Finset.univ.image L.anchor)
  s.sup' (by exact ⟨0,Finset.mem_insert_self ..⟩) id

lemma horizon_pos (L : Layout W) : 0 ≤ horizon L :=
  Finset.le_sup' (f:=id) (Finset.mem_insert_self ..)

lemma horizon_fits (L : Layout W) : L.Fits (horizon L) :=
  fun i => Finset.le_sup' (f:=id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L.anchor
    (Finset.mem_univ i)))

lemma horizon_le {L : Layout W} (ha : 0 ≤ a) (f : L.Fits a) : horizon L ≤ a := by
  unfold horizon
  refine Finset.sup'_le _ id ?_
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|e
  · exact ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
  exact f i
end
end NewtonI.Coordinates

