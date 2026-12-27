import NewtonI.Coordinates.Envelope
import NewtonI.Outside.Labels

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
variable {f : Trial A → Prop} {L : Layout H.verts}

def realized (f : Trial A → Prop) : Set (State A.n) :=
  {x | ∃ P : Trial A, f P ∧ P.P.x = x}

def chartHull (L : Layout H.verts) (bg : Background) (f : Trial A → Prop) : Set (State A.n) :=
  envelope L (Trial.tagMap A H.verts (nu bg)) (realized f)

lemma chartHull_meas (L : Layout H.verts) (bg : Background) (f : Trial A → Prop)
    (hn : 0 < (A.n:ℝ)) : MeasurableSet (chartHull (H:=H) L bg f) := by
  exact envelope_meas L _ hn (Trial.tag_meas A _ _)

theorem coded_chart (hn : 0 < (A.n:ℝ)) (L : Layout H.verts) (f : Trial A → Prop)
    (used : ∀ R, f R → PrefixOK R ch C₀)
    (sec : ∀ R S, f R → f S → R.ExteriorLabels S H.verts →
      L.Fits (R.commonTime S) ∧ 1/2 ≤ |(L.matrix (twin R S).ha (twin R S).whole).det|) :
    realized f ⊆ chartHull (H:=H) L bg f ∧
    ∀ b, InvertibleOn (measure L b) (fill b ⁻¹' chartHull (H:=H) L bg f) := by
  have b : CodedSecants L (Trial.tagMap A H.verts (nu bg)) (realized f) hn := by
    rintro _ ⟨R,r,rfl⟩ _ ⟨S,s,rfl⟩ e
    have same : R.ExteriorLabels S H.verts := by
      unfold Trial.ExteriorLabels
      rw [Trial.L,(used R r).choice]
      exact e
    obtain ⟨fit,low⟩ := sec R S r s same
    exact ⟨_,(twin R S).ha,(twin R S).left,(twin R S).right,fit,low⟩
  exact ⟨b.subset,b.invertible (fun _ _ => Trial.tag_congr A H.verts _)⟩
end
end NewtonI.Coordinates
