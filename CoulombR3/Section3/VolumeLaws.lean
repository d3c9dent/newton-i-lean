import CoulombR3.Section3.VolumeSlowEdge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable {z₂ : Phases (Ed q) × PhasePoint}


def tariff (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :=
  if lost q e then bridgePin w B n (coarse w H m)
  else if tagged F₀ q e ∧ e ∉ use then slowMeasure w B U n else basicPin w B A n

lemma tariff_meas (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :
    Measurable (tariff w B U A q m F₀ use e) := by
  unfold tariff; split
  · exact bridge_meas ..
  split
  · exact slow_meas ..
  exact free_meas ..

lemma tariff_fin (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q)
    (j : RoughPin) : tariff w B U A q m F₀ use e j ≠ ⊤ := by
  unfold tariff; split
  · exact bridge_fin _ _ _ _ _ j
  split
  · exact slow_fin _ _ _ _ _ j
  exact free_fin _ _ _ _ _ _ j

structure Survey (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b n : ℕ) : Prop where
  chart : Charts w B U M ε d Z D A k b n
  bound : Bounded w B A n
  trace : TraceOK w B A n
  slow : SlowOK U n (sizeR w B) w.p.nu B.T B.Tbar A

lemma surveys (u : w.Clocks B U M) (cur : Curvature B) (e : w.Tiny ε) (s : Pins.Slots w.g w.ν d)
    (g : w.γ < Restoration.top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    Survey w B U M ε d Z D A k b n := by
  filter_upwards [charts u cur e s g] with Z x
  intro D dp du k b
  filter_upwards [self_mem_nhdsWithin,x D dp du k b] with A ap a
  have r : 0 < sizeR w B := zero_lt_one.trans_le (boundsR _ _).1
  filter_upwards [a,bounded w B ap,trace_ok w B ap,
    tendsto_natCast_atTop_atTop.eventually (slow_ok U r w.p.hnu_pos B.hT B.hTbar ap)]
      with n s u g h
  exact ⟨s,u,g,h⟩

lemma Survey.price (a : Survey w B U M ε d Z D A k b n)
    (r : τ (history P 0) = P.t₁)
    (p : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (radius w H m) P z₂) (j : Ed q) :
    priceAt B A τ o j (history P 0,v) ≤
    charge q (bridgeCost w B A n (coarse w H m)) j * tariff w B U A q m F₀ use j (v j,z₂.1 j) := by
  unfold tariff
  split
  next h =>
    obtain ⟨C,s⟩ := a.chart.restore H m
    exact p.lost_edge s.tiny a.bound a.trace s.ap r rel j h
  next h =>
    rw [charge,ite_eq_right h,mul_one]
    split
    next u => exact p.slow_edge a.chart a.bound a.slow r rel j u.1
    next a' =>
      rw [rel.kept j (not_not.mp h),datum,ite_eq_right
        (fun t => a' ⟨p.pair_tag j t.1,t.2⟩)]
      exact p.free_edge a.bound r o j

end
end CoulombR3.Section3.TreeVolume
