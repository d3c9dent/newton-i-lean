import CoulombR3.Section3.SpeedRare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

def shell (B : ExtendedBackground) (A : ℝ) (p : LocalTestParams) (e f : LocalEdge P) :=
  ∃ j ∈ Stop.shells n, (P.N^p.lam ≤ Wt e B.T B.Tbar A (e.scaleWindow j) P.t₁ ∨
    (LocalEdge.dyadicScale j ≤ P.N^(-p.sigma) ∧ P.N^(-p.a) ≤ Dt e B.Tbar (e.scaleWindow j) P.t₁)) ∧
    P.N^(1-p.rho) * LocalEdge.dyadicScale j^2 ≤ Wt f B.T B.Tbar A univ P.t₁

def pointTest (B : ExtendedBackground) (A : ℝ) (p : LocalTestParams) (e f : LocalEdge P) :=
  P.N^(1-p.rhoStar) * e.initialScale^2 ≤ Wt e B.T B.Tbar A univ P.t₁ ∧
    P.N^p.lamStar ≤ Wt f B.T B.Tbar A univ P.t₁

def occurrence (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) : Mark :=
  fun {_} {P} _ _ => ∃ e f : LocalEdge P, e.Adj f ∧
    (shell B A r.p e f ∨ pointTest B A r.p e f)

def alarm (r : Coordinates.Range) (B : ExtendedBackground) (A ρ h : ℝ) : Mark :=
  fun {_} {P} _ _ => ∃ e f : LocalEdge P, e.Adj f ∧ ∃ Q, Near r B e Q ∧
    ((P.N^h ≤ Section3.weight B A e ∧ P.N^(1-ρ)*Q^2 ≤ Section3.weight B A f) ∨
     (P.N^(1-ρ)*Q^2 ≤ Section3.weight B A e ∧ P.N^h ≤ Section3.weight B A f))

lemma from_shell (ap : 0 < A) (bd : TreeVolume.Bounded r B A n)
    (lg : logOK r.p A n)
    (pr : Prepared r B A D₀ Z M₀ hn hc)
    (hit : occurrence r B A hn hc) :
    alarm r B A r.p.rho (r.p.sigma/2) hn hc ∨ alarm r B A r.p.rhoStar r.p.lamStar hn hc := by
  have l := track ap pr
  obtain ⟨e,f,adj,m⟩ := hit
  rcases m with ⟨j,_,v,w⟩|⟨v,w⟩
  · left
    refine ⟨e,f,adj,LocalEdge.dyadicScale j,?_,.inl ⟨?_,w.trans (wt_le l f _)⟩⟩
    · have h : (e.scaleWindow j).Nonempty := by
        by_contra! h
        rcases v with v|⟨_,v⟩
        · rw [Wend _ _ _ _ l.nn,h,measureReal_empty] at v
          exact (Real.rpow_pos_of_pos P.hN _).not_ge v
        rw [Dend _ _ l.nn,h,measureReal_empty] at v
        exact (Real.rpow_pos_of_pos P.hN _).not_ge v
      obtain ⟨t,u⟩ := h
      exact near bd pr.pref ⟨le_min l.nn (le_max_right ..),min_le_left ..⟩ u.2
    rcases v with v|⟨t,z⟩
    · refine (Real.rpow_le_rpow_of_exponent_le (by linarith [l.three] : 1 ≤ P.N) ?_).trans (v.trans (wt_le l _ _))
      unfold LocalTestParams.sigma;linarith [r.p.hlam_pos]
    exact d_bin l (by rw [l.size];exact lg) t z
  exact .inr ⟨e,f,adj,e.initialScale,near bd pr.pref ⟨le_rfl,l.nn⟩ le_rfl,
    .inr ⟨v.trans (wt_le l _ _),w.trans (wt_le l _ _)⟩⟩

end
end CoulombR3.Section3.VelocityTest
