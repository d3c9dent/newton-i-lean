import NewtonI.Coordinates.DeepNear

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

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
open Exterior Layout
variable {T : Twin P Q} {t : H.verts → ℝ} {i j : H.verts} {d : ℝ}
def holeRate (bg : Background) (N : ℝ) := 64*Real.log N*N^(-(pinParam bg 0).chi/10)

lemma deep_slot (a : PrefixOK P ch C₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (hd : 0 ≤ d) (w : SparseWindow bg d (pinParam bg 0).chi P.N) :
    Room (response bg 0 P.N) (endBound bg 0 P.N) (flat (loadPrice bg A.b))
      (lastFee (d*Real.log P.N) (loadPrice bg A.b)
        (incidentFee (pinParam bg 0) P.N) (backflow P bg) (P.N^(-nu bg))
        (P.N^(-(pinParam bg 0).chi/2)) (holeRate bg P.N)) (gate bg) := by
  have hp := P.nn
  have lp := Real.log_pos P.G.N_one
  have hb := A.bp
  have hχ := chi_pos bg 0
  have hc : (pinParam bg 0).chi = pinLevels bg 0 / 1000 := rfl
  refine w.1 _ _ _ _ _ _ _ (by positivity) le_rfl
    (by unfold loadPrice; positivity) (s.tight.loaded a.choice (Nat.zero_le _))
    (by unfold incidentFee; positivity) ?_ (by unfold backflow; positivity)
    (backflow_small (a.facts s m 0 (Nat.zero_le _))) (by positivity) ?_ (by positivity) ?_
    (by unfold holeRate; positivity) le_rfl
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le P.one (by linarith)) (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [hc,hχ,pin_level_le bg 0])
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)

theorem compare_deep_labels (a : Descent P ch C₀ H t) (b : Descent Q ch C₀ H t)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (same : P.ExteriorLabels Q H.verts)
    (hd : 0 ≤ d) (w : SparseWindow bg d (pinParam bg 0).chi P.N)
    (size : ((edges H.coe).card:ℝ) ≤ d * Real.log P.N) :
    1/2 ≤ |((absolute t).matrix (twin P Q).ha (twin P Q).whole).det| := by
  have f := a.fits b
  obtain ⟨fb⟩ := (control_both_labels s m a.toPrefixOK b.toPrefixOK same).2 a.deep b.deep
  have x := absolute_start s m a.toPrefixOK b.toPrefixOK a.deep b.deep f
  have hs := deep_sparse a.deep b.deep a.toPrefixOK b.toPrefixOK s m w size
  have bd := deep_slot a.toPrefixOK s m hd w
  have gp : (gate bg) + 0 ≤ Real.log 2 := by
    rw [add_zero,gate,toll,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (by linarith [Nat.cast_nonneg (α:=ℝ) (stages bg)])
  refine install_det (p:=testParams bg) (J:=edges H.coe) (E:=edges H.coe) ?_ f fb bd x gp
  have hb := A.bp
  have hp := P.nn
  refine ⟨by unfold loadPrice; positivity,by unfold incidentFee; positivity,
    by unfold backflow; positivity,by positivity,by positivity,by simp,by simp,size,
    Finset.Subset.refl _,a.exclusive,?_,hs,?_⟩
  · simp [Thin]
  intro r hr U X reg Y y cb i j e
  have adj : H.coe.Adj i j := edges_iff.mp e
  obtain ⟨near,adjacent⟩ := deep_near a b s m adj
  have time : t i ∈ P.commonSet Q := ⟨(a.inside i).1,le_min (a.inside i).2 (b.inside i).2⟩
  exact ⟨t i,pin_absolute hr (by simp) (Finset.mem_union_left _ e) f reg y cb adj.ne
    (a.same i j adj) time adjacent,near⟩

/-- Proposition deep. The argument permits different prefix endpoints, and
does not require any smoothness of the rule selecting the descent interval. -/
theorem p_deep (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (hd : 0 ≤ d) (w : SparseWindow bg d (pinParam bg 0).chi A.n)
    (size : (H.edgeSet.ncard:ℝ) ≤ d * Real.log A.n)
    (b : CoulombR3.Section2.Particles.State A.n) (t : H.verts → ℝ) :
    InvertibleOn (measure (absolute t) b)
      (face b H fun P => Descent P ch C₀ H t) := by
  apply Align
  intro P Q a e ext
  rw [← edge_count] at size
  exact ⟨a.fits e,compare_deep_labels a e s m (Trial.ext_init P Q H.verts ext) hd w size⟩

/- Specializations to identical exterior phases. -/
theorem compare_deep (a : Descent P ch C₀ H t) (b : Descent Q ch C₀ H t)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (same : ∀ i, i ∉ H.verts → P.P.x i = Q.P.x i)
    (hd : 0 ≤ d) (w : SparseWindow bg d (pinParam bg 0).chi P.N)
    (size : ((edges H.coe).card:ℝ) ≤ d * Real.log P.N) :
    1/2 ≤ |((absolute t).matrix (twin P Q).ha (twin P Q).whole).det| :=
  compare_deep_labels a b s m (Trial.ext_init P Q H.verts same) hd w size

end
end NewtonI.Coordinates
