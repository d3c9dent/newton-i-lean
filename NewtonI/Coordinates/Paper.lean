import NewtonI.Coordinates.Deep
import NewtonI.Coordinates.Faces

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
variable {d : ℝ}

def observe {n : ℕ} {V : Set (Fin n)} (b : CoulombR3.Section2.Particles.State n)
    (t : V → ℝ) (x : Phases V) : Phases V := fun i => evolve (t i) (fill b x) i

lemma observe_eq {t : H.verts → ℝ} (ht : ∀ i, 0 ≤ t i)
    (b : CoulombR3.Section2.Particles.State A.n) :
    observe b t = measure (absolute t) b := by
  funext x i
  rw [measure,slide_val]
  have ha : (absolute t).anchor i = t i := max_eq_left (ht i)
  have hz : (absolute t).shift i = 0 := min_eq_right (ht i)
  have none : (absolute t).parent i = none := rfl
  simp only [hz,zero_smul,add_zero,Prod.mk.eta,unsheared,ha,Layout.root _ none,observe]

theorem p_deep_observe (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (hd : 0 ≤ d) (w : SparseWindow bg d (pinParam bg 0).chi A.n)
    (size : (H.edgeSet.ncard:ℝ) ≤ d * Real.log A.n)
    (b : CoulombR3.Section2.Particles.State A.n) (t : H.verts → ℝ) :
    InvertibleOn (observe b t) (face b H fun P => Descent P ch C₀ H t) := by
  rcases (face b H fun P => Descent P ch C₀ H t).eq_empty_or_nonempty with z | ⟨_,P,y,_⟩
  · simp [z,InvertibleOn]
  rw [observe_eq (H:=H) (fun i => (y.inside i).1)]
  exact p_deep s m hd w size b t

/-- Common choices for the unseeded forest and for an arbitrary fixed
logarithmic budget of disjoint descent pairs. -/
theorem coordinates_and_deep (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀)
    (hd : 0 ≤ d) :
    ∃ η : ℝ, ∃ hp : 0 < η, η ≤ err ∧
      ∃ ch : FixedChoice bg η hp, ∀ n ≥ ch.N0, Tuned bg ch Mp C₀ n ∧
        ∀ {A : Cover.Family}, A.n = n → Matches bg A A.n →
          ∀ (b : CoulombR3.Section2.Particles.State A.n) (H : Full A.n),
          (∀ (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (u : PairId A.n → ℝ)
            (t₀ : H.verts → ℝ) (v : FixedLabels p),
            InvertibleOn (measure (gaugeAt p l u t₀) b)
              (face b H fun P => Ready P ch Mp C₀ p l u t₀ ∧ Records P bg p v)) ∧
          ((H.edgeSet.ncard:ℝ) ≤ d * Real.log A.n →
            ∀ t : H.verts → ℝ, InvertibleOn (observe b t)
              (face b H fun P => Descent P ch C₀ H t)) := by
  obtain ⟨η,hp,le,ch,a⟩ := choose_tuned bg he Mp hc
  obtain ⟨k,ok⟩ := eventually_atTop.1 (sparse_window bg hd)
  let ch' : FixedChoice bg η hp := { ch with N0 := max k ch.N0 }
  refine ⟨η,hp,le,ch',fun n hn => ?_⟩
  have sn : Tuned bg ch' Mp C₀ n := by
    obtain ⟨a,b,c,d,e,f,g,i,j⟩ := a n (le_trans (le_max_right k ch.N0) hn)
    exact ⟨a,b,c,d,e,f,g,i,j⟩
  refine ⟨sn,?_⟩
  intro A e m b H
  have ss : Tuned bg ch' Mp C₀ A.n := e.symm ▸ sn
  have sw := ok A.n (e.symm ▸ le_trans (le_max_left k ch.N0) hn)
  exact ⟨p_coordinates_ordinary ss m b, fun size => p_deep_observe ss m hd sw size b⟩

end
end NewtonI.Coordinates

