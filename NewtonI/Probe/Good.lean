import NewtonI.Probe.Intersection
import NewtonI.Probe.Intervals

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

def Passes (S : NewtonSample A.D.B A.n Ω) (q : Settings) (K : ℕ) (R C : ℝ) (ω : Ω) :=
  ∀ {k}, k ≤ K → ∀ (X : Selection A k) (u : ℝ), Class q R u X → ∀ i : Fin k,
    pullWindows A.D.B (X.X i) (X.V i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R u C

def Singles (S : NewtonSample A.D.B A.n Ω) (q : Settings) (K : ℕ) (R D : ℝ) :=
  ∀ {k}, k ≤ K → ∀ (X : Selection A k) (u : ℝ), Class q R u X → ∀ i : Fin k, ∀ ω,
    probeSingleBounds (X.X i) (X.V i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R u D

lemma Ready.single (r : Ready A q K R W) (h : Tests S K C c D) : Singles S q K R D := by
  intro k hk X u x i
  exact (h _ r.scaled (r.accepted hk x i)).1

theorem Ready.event (r : Ready A q K R W) (hC : 0 ≤ C) (hD : 0 ≤ D) (h : Tests S K C c D) :
    High S.P (probCost A.n K q R W C c) (Passes S q K R (bound A.D.B C D)) := by
  have := S.hP
  apply (r.check_grid hC h).given (support_meas S) S.ae_all_mem_support
  intro ω hs all k hk X u x i
  let P := path X x.time r.scaled.positive i
  apply pullWindows_of_closed
  apply Path.all_closed (P:=P) (S:=S) hs r.scaled hC hD (x.slow _ i)
    ((h _ r.scaled (r.accepted hk x i)).1 ω) x.time.1
  intro j hj
  obtain ⟨Q,hQ,near,member,grid⟩ :=
    all k hk j X (x.down ⟨grid_nonneg _ _,hj⟩) i
  exact ⟨Q,hQ,near,(h _ r.scaled member).1 ω,grid⟩


end
end NewtonI.Probe
