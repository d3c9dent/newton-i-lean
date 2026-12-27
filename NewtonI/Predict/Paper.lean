import NewtonI.Predict.Size
import NewtonI.Predict.Compare
import CoulombR3.Section2.RoughPulseMeasurable
import CoulombR3.Section2.PackLemma

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}

structure Universal (U : System) : Prop where
  ms : Measurable U.speed
  mf : Measurable (uncurry U.force)
  speed : ∀ z, U.speed z ∈ Ioc 0 1
  integrable : ∀ z, Integrable (U.force z)
  negative : ∀ z u, u < 0 → U.force z u = 0
  symmetry : ∀ G : R3 →L[ℝ] R3, (∀ x, ‖G x‖ = ‖x‖) → ∀ z,
    U.speed (spin G z) = U.speed z ∧ ∀ r, U.force (spin G z) r = G (U.force z r)

theorem universal (U : System) : Universal U :=
  ⟨U.speed_meas,U.force_meas,fun z => ⟨U.speed_pos z,U.speed_one z⟩,U.force_int,
    fun z _ h => U.force_negative z h,fun G g z => ⟨U.speed_spin G g z,U.force_spin G g z⟩⟩

structure Prediction (U : System) (P : Trial A) (e : Edge A.n) (t W : ℝ) : Prop where
  speed : P.G.Q e/6 ≤ U.speed (token P e t) ∧ U.speed (token P e t) ≤ 2*A.M*P.G.Q e
  data : ‖(token P e t).2.1‖ + ‖(token P e t).2.2‖ +
    (∫ u, ‖U.force (token P e t) u‖) ≤ W^4 * U.speed (token P e t)
  hardimp : (∫ r in P.P.J, ‖P.P.force e.l e.r r - U.force (token P e t) r‖) ≤ P.N^(-(1:ℝ)/8)
  width_bound : P.G.h e ≤ W^5 * P.N^(-(11:ℝ)/20)
  time : t ∈ Icc (-(width P.N/2)) A.T
  side : ∀ u ∈ A.I, U.speed (token P e t) ≤
    ‖(token P e t).2.2 + (2:ℝ) • (∫ r in max t 0..u, U.force (token P e t) r)‖
  tail : (∫ r in {r | width P.N ≤ |r-max t 0|}, ‖U.force (token P e t) r‖) ≤ width P.N

theorem Hard.prediction (L : Hard P bg e t) :
    Prediction (model P) P e t (slack bg A) := by
  refine ⟨L.compare,L.magnitude,L.hardimp,L.h,⟨?_,?_⟩,?_,L.tail_guess⟩
  · exact ((abs_le.mp L.spin_time).1.trans (min_le_left ..))
  · exact (le_max_left ..).trans (P.P.full L.anchor).2
  intro u hu
  have g := L.launch.side hu
  rw [L.anchor_time] at g
  exact g

/-- §7.1. The same Borel functions work for all histories, labels and pin times.
Inside the unused comparison core we use a harmonic continuation. -/
theorem l_hardpredict (bg : Background) (he : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∃ U : System, Universal U ∧ U.T = bg.T ∧
      ∀ {A : Cover.Family}, Matches bg A n → ∀ P : Trial A, P.q = qChoice bg err he →
        P.Stopped → ∀ (e : Edge A.n) (t : ℝ),
          P.N ^ (7/10:ℝ) < P.G.w e → t ∈ edgeSupport P e →
          |t-P.G.τ e| ≤ slack bg A * P.G.h e → Prediction U P e t (slack bg A) := by
  filter_upwards [prepared bg he,eventually_ge_atTop 1] with n b hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let U := frozen n bg.T (df bg err) hp bg.hT
  refine ⟨U,universal _,rfl,?_⟩
  intro A m P h s e t w z c
  have y : Hard P bg e t := ⟨b m P h,s,w,z,c⟩
  have f : model P = U := by
    have eq : P.N = n := congrArg Nat.cast m.1
    have ef : P.q.df = df bg err := by rw [h];rfl
    simp only [model,U,frozen,eq,m.2.1,ef]
  rw [←f]
  exact y.prediction

end
end NewtonI.Predict
