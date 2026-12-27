import CoulombR3.Section3.SeedReveal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

theorem Seat.Transfer.pay {f₁ : State n × TreeVolume.Times a.q → ℝ≥0∞}
    (z : O.S) (tab : Tables r B U A d bM n) (m : MeasurableSet T)
    (rc : AdmissibleRoute r B U A ε D₀ Z b₀ η k a O.hn (O.hc z))
    (bound : Heavy r B A O.hn (O.hc z) (a.J.map H.hom))
    (tr : p₁.Transfer B U bM d Z A k b O.hn (O.hc z) T b₂ G₀)
    (mr : MeasurableSet R')
    (h : covering a.q (p₁.space O U bM d ε b₀ η k b) R' z.val)
    (cov : Covers (B:=B) (U:=U) (bM:=bM) (ε:=ε) (d:=d) (Z:=Z) (D₀:=D₀) (A:=A) (b₀:=b₀)
        (k:=k) (b:=b) r a.mode a.turn a.origin p₁.use p₁.u a.i a.F a.S (G₀ ∘ focus a.J) f₁) :
    contribution r B A ε O.hn (O.hc z) (a.J.map H.hom) H T b₂ ≤
      ENNReal.ofReal (inflate r H ε (delta a.q a.J a.F) 0) *
        portion B A O.τ a.turn R' f₁ z.val := by
  have vc := rc.compatible tab.ap (O.good z)
  have eq : O.τ (history (O.P z) 0) = (O.P z).t₁ := by rw [O.start,O.stop]
  have q := fixed_charge (b₂:=b₂) tab.ap vc bound eq m
  rw [← O.start z] at h
  have cv := fibers_cover vc.1 tab.ap a.span h (p₁.space_meas O tab _ _ _ _ _) mr eq a.turn
  rw [O.start] at q cv
  obtain ⟨w,le,g⟩ := tr
  rw [orient_time vc.1 eq a.turn,O.start] at le
  refine q.trans (mul_le_mul_right (le.trans (lintegral_mono_ae ?_)) _)
  filter_upwards [cv] with v hv
  by_cases u : ∀ᵐ t ∂probabilities a.q (clocks B A O.hn (O.hc z)), w (stitch a.q (v,t)) = 0
  · exact (lintegral_eq_zero_of_ae_eq_zero u).le.trans bot_le
  obtain ⟨t,t₁,t₂⟩ := show ∃ t, ((history (O.P z) 0,stitch a.q (v,t)) ∈
      p₁.space O U bM d ε b₀ η k b → (z.val,v) ∈ R') ∧ w (stitch a.q (v,t)) ≠ 0 from by
    by_contra! q
    exact u (hv.mono fun t g => q t (by rwa [O.start]))
  obtain ⟨l,m₀⟩ := g _ t₂
  have mem : (z.val,v) ∈ R' := t₁ (by
    rw [O.start];exact ⟨(z,_),⟨rc,l⟩,rfl⟩)
  rw [Set.indicator_of_mem mem]
  have a₁ := l.realizes vc
  rw [project_stitch] at m₀ a₁
  have q := cov _ _ a₁ _ m₀
  rw [O.start] at q
  exact q

end
end CoulombR3.Section3.Specification
