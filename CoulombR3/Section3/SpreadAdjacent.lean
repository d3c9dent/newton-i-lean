import CoulombR3.Section3.SpreadImpulse
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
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
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {e : LocalEdge P} {Y₁ Y₂ : Set ℝ}
    (tab : Pins.Timetable P B U r.base A d bM)

theorem pressure (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, r.Prefixes B A P → Pressure U P B A := by
  let k := 2*(bulkK0 r.β : ℝ)*bulkTraceConst B.toVlasovBackground r.β
  have kp : 0 ≤ k := by unfold k; positivity [bulkTraceConst_pos B.toVlasovBackground r.β]
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground r.β r.γ
    r.hβ r.hβγ r.hγ r.C r.hC A ap r.c r.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,bulk_middle r.hγ cp,
    scale_trace (show (0:ℝ) < 1/1000 by norm_num) (show 0 < 1+k by linarith) ap,
    minor U] with n hn n3 m q u P x e h
  obtain ⟨_,_,S,sample,s,sys,state,sep,probe,tr,arm,_⟩ := x.first
  obtain ⟨co,groups,rem,_⟩ := ok n hn S sample s P sys state sep probe tr arm
  have f := sys.2.2.2.1
  have l := sys.2.2.2.2.1
  have z : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,(physical x.first).nn⟩
  have v := (localPair_trace_of_bulk sys n3 ap groups e.property.2.2 z).1
  by_contra! no
  refine h ⟨0,z,fun t ht => ?_⟩
  have rr i A₀ (hA : IsBulkAdmissible (bulkStrongGraph P B.T A r.β) (bulkK0 r.β) i A₀)
      (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkRemainderIntegral B.toVlasovBackground P i A₀ t‖ ≤ Restoration.R (1/20) n :=
    (rem i _ hA t ht.1 ht.2).trans (m t (ht.2.trans (sys.2.1.trans B.hT_le_one)))
  refine (localPairCorrection_of_bulk sys n3 ap B.hTbar co groups rr e no ht).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v U.he.le)
  rw [l]
  refine le_trans (add_le_add le_rfl ?_) u
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : k ≤ 1+k) (Real.sqrt_nonneg _)) ?_
  exact q (3/10) _ le_rfl

def Licensed (r : Coordinates.Range) (U : Pins.Calibration) (P : GroupSystem n)
    (B : ExtendedBackground) (A : ℝ) :=
  ∀ e : LocalEdge P, P.N^(2*r.p.lam) ≤ Pins.weight B A e →
    e.IsolatedAtSpeed B.toVlasovBackground U.ε

lemma license (cl : r.Clocks B U bM) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, r.Prefixes B A P → Licensed r U P B A := by
  obtain ⟨_,_,_,_,u⟩ := Pins.calibrated U cl.avail r.p r.hβ r.hβγ r.hγ r.hC ap r.hc
  filter_upwards [u] with n h P x
  obtain ⟨w,_⟩ := h P x.first
  exact w.heavy

end
end CoulombR3.Section3.Spread
