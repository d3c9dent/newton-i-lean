import NewtonI.Retry.Path

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

open Physical.Prefix
lemma raw_factor (R : Trial A) {err : ℝ} (herr : 0 < err)
    (hT : A.T = bg.T) (hH : A.H = bg.H)
    (hq : R.q = qChoice bg err herr)
    (h288 : (288 : ℝ) ≤ R.N ^ (d2 bg / 4)) :
    R.K ≤ R.N ^ (d2 bg / 2) := by
  have hd := d2_pos bg
  have hb : A.b = R.N ^ kappa bg err := by
    rw [R.scale, hq]
    rfl
  have hp : profilePower A = bg.p := profile_eq_bg (A := A) hT hH
  have hbud := kappa_pin_budget bg herr
  have hpow : A.b ^ (13 * Settings.power (profilePower A)) ≤
      R.N ^ (d2 bg / 4) := by
    have hκ := kappa_pos bg herr
    have hexp : kappa bg err * ((13 * Settings.power (profilePower A) : ℕ) : ℝ) ≤
        d2 bg / 4 := by
      have hcast : ((13 * Settings.power (profilePower A) : ℕ) : ℝ) =
          13 * (Settings.power bg.p : ℝ) := by
        rw [hp]
        norm_cast
      rw [hcast, mul_comm]
      exact hbud.le
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one hexp
  have hK : R.K ≤ R.N ^ (d2 bg / 2) := by
    rw [R.K_power]
    have := mul_le_mul h288 hpow (pow_nonneg A.bp.le _) (Real.rpow_nonneg R.nn.le _)
    refine this.trans_eq ?_
    rw [← Real.rpow_add R.nn]
    ring_nf
  exact hK

lemma outside_small (hk : P.K ≤ P.N^(d2 bg / 2)) :
    P.K/(P.N*(here P.N^2)^2) < P.N^(-(1/1000:ℝ)) := by
  apply (div_lt_iff₀ (mul_pos P.nn (pow_pos (pow_pos (Real.rpow_pos_of_pos P.nn _) 2) 2))).mpr
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_mul_natCast P.nn.le]
  rw [←mul_assoc,←Real.rpow_add_one P.nn.ne',←Real.rpow_add P.nn]
  refine hk.trans_lt (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one ?_)
  norm_num
  linarith only [d2_lt bg]

lemma far_point (q : P.Stopped) (s : P.traceSize)
    (hk : P.K ≤ P.N^(d2 bg / 2))
    (y : P.N^(-(1/1000:ℝ)) ≤ P.G.R e)
    (l : r₀ ∈ Icc (-P.P.a.a) A.T) :
    ∃ z ∈ edgeSupport P e, lag P.N ≤ |z-r₀| ∧
      ‖P.P.y e.l e.r (max z 0)‖ ≤ here P.N := by
  let F := {z | P.G.Δ < |z-r₀|}
  let g := P.G.path e
  let E := g.out (here P.N^2)
  let : IsFiniteMeasure (P.G.μ e) := (P.G.extra e).ω.finite
  have h : P.G.R e ≤ (P.G.μ e).real F := by
    rw [Local.Edges.R,PrefixMass.spread]
    have z := PrefixMass.at_end ((P.G.extra e).ω.end_time g.origin) F
    refine le_trans ?_ z.le
    apply csInf_le
    · exact ⟨0,by rintro _ ⟨_,_,rfl⟩;exact measureReal_nonneg⟩
    exact ⟨r₀,l,rfl⟩
  by_contra! b
  have incl : F ⊆ E ∪ (edgeSupport P e)ᶜ := by
    intro z hz
    by_cases v : z ∈ edgeSupport P e
    · left
      change here P.N ^ 2 < g.r (g.clip z) * g.q (g.clip z)
      rw [show g.clip z = max z 0 from min_eq_right (max_le v.2 P.P.origin)]
      exact lt_of_not_ge (fun hh => (b z v (le_of_lt hz)).not_ge (small_distance P (e:=e) (t:=max z 0) hh))
    exact .inr v
  have m := (measureReal_mono (μ:=P.G.μ e) incl).trans (measureReal_union_le _ _)
  have nul : (P.G.μ e).real (edgeSupport P e)ᶜ = 0 := by
    rw [Measure.real,edgeSupport,P.edge_compl_null,ENNReal.toReal_zero]
  rw [nul,add_zero] at m
  have k := P.outreach q s.1 e (pow_pos (Real.rpow_pos_of_pos P.nn (-(1/5:ℝ))) 2)
  exact (outside_small hk).not_ge (y.trans (h.trans (m.trans k)))


end
end NewtonI.Retry


