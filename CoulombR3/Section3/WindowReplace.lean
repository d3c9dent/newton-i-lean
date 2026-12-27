import CoulombR3.Section3.WindowChair
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)

include legal elig in
lemma accepted (m : name f ∈ (a.J.map H.hom).edgeSet) :
    t₀ (name f) ∉ Pins.exceptions B U r.base A d f := by
  have y := (elig.1 _ (Subgraph.edgeSet_mono (mapped_le a.J) m)).2
  rw [Function.comp_apply,show labels hn hc (name f) = f from labels_inverse hn hc f] at y
  exact y

include vc hit legal elig given tab in
lemma central (m : name e ∈ (a.J.map H.hom).edgeSet) :
    |t₀ (name e) - F₁.tau| ≤ bM*F₁.h := by
  have n₁ : 1 ≤ P.N := by linarith [tab.large]
  have cent : Pins.centred B U A e := by
    have z := hit.big
    rw [←omega_weight (show Prefix B r.p r.β r.γ r.C A r.c P from vc.1.phys.first)
      tab.large tab.pos,←tab.size] at z
    exact ⟨(tab.peak e).mp ⟨_,hit.peak⟩,(Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num)).trans z⟩
  have w := Subgraph.edgeSet_mono (mapped_le a.J) m
  have t := (Pins.cut_spec legal.2.2 w (elig.1 _ w).1).2.2
  rw [show labels hn hc (name e) = e from labels_inverse hn hc e] at t
  simpa only [Pins.centralBand,mem_ofPred_eq,Pins.Calibration.width,Pins.Calibration.centre,hit.peak,
    Option.elim_some] using t ⟨cent,.inl given⟩

include vc el rk root legal elig in
lemma sit : (chair a u₁).Lives B U bM d Z A k b hn hc t₀ := by
  refine Seat.ordinary vc (legal.sub elig) le_rfl ?_ (fits rk el root _)
  have d := ((Seat.original vc (legal.sub elig) le_rfl).realizes vc).clock u₁.val
  exact fun _ _ => ⟨le_max_right ..,max_le d.2 (physical vc.1.phys.first).nn⟩

include vc el fl' rk root legal elig pair tab in
lemma replaced (small : (f.dStar B.Tbar).real univ ≤ P.N^(-r.p.a/2))
    (m : s ∈ Pins.domain B f) :
    (chair a u₁).Lives B U bM d Z A k (b+1) hn hc (update t₀ (name f) s) := by
  have o := sit vc rk el root legal elig
  have y := TreeVolume.shift o.1 (never_cross rk pair.next) (by
    rw [show labels hn hc (name f) = f from labels_inverse hn hc f];exact small)
    (by rw [show labels hn hc (name f) = f from labels_inverse hn hc f]; exact m)
  refine ⟨y,?_,?_,?_,fits rk el root _⟩
  · have u := change_tracks o.2.1 {name f} B.hT.le
      (fun j m => ⟨(o.1.time j m).1.2.trans tab.maxTime,(y.time j m).1.2.trans tab.maxTime⟩)
      (fun j _ e => update_of_ne (by simpa using e) _ _)
    rw [show r.variation Z k (b+1) = r.variation Z k b + 2*({name f} : Finset _).card by
      simp [Coordinates.Range.variation,Pins.shifts,Pins.variationCap];ring]
    exact u
  · intro j h hn' hc'
    have ne : label a.q j ≠ name f :=
      fun t => h ((label_injective _ (t.trans fl'.symm)).symm ▸ u₂.2)
    have eq : project a.q (update t₀ (name f) s) j = project a.q t₀ j := update_of_ne ne _ _
    simp only [eq]
    exact o.2.2.1 j h hn' hc'
  intro j h
  have eq : project a.q (update t₀ (name f) s) u₁.val = project a.q t₀ u₁.val :=
    update_of_ne (by rw [el];exact name_ne hn hc pair.adj) _ _
  change pin _ ∈ _
  rw [eq]
  exact o.2.2.2.1 _ h

end
end CoulombR3.Section3.WindowTest
