import CoulombR3.Section3.NearBid
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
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

variable (u : Only B A hn hc (a.J.map H.hom) e)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (bm : 0 ≤ bM) (fund : Frame.Funds r B U bM (VelocityTest.limit r k η) n)
  (tg : Pivot.Tight B data.field n) (source : Pivot.Contact r B A n)
  (paid : Pivot.Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)
  (m : Modest r B U bM A θ (VelocityTest.limit r k η) n)

variable (fin : Funded B A e)
    (loss : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ debt r)
    (bf : 4*(n:ℝ)^(debt r) ≤ (n:ℝ)^(1/10000-mu₀))
    (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet)

def surge (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ) (k : ℕ) : Mark :=
  fun {n} {P} hn hc => ∃ I Y, ∃ S : Finset (Sym2 (Fin n)), ∃ e : LocalEdge P,
    Grown r B A b₀ η k (labels hn hc) I Y ∧ loopSet ⊤ S ∧ (↑S : Set _) ⊆ Y.edgeSet ∧
    Reduction.loss n (Section3.total B A (labels hn hc)) Y ≤ debt r ∧
    Only B A hn hc Y e ∧ Funded B A e

lemma locate_scale (p : 1 ≤ (n:ℝ)) (a : r.Prefixes B A P) (e : LocalEdge P) :
    (n:ℝ)^(-(1/3:ℝ)) ≤ e.initialScale ∧
    ∃ i : Bin n, bin n i ≤ e.initialScale ∧ e.initialScale ≤ 2*bin n i := by
  have tr := physical a.first
  have low : P.N^(-(1/3:ℝ)) ≤ e.initialScale :=
    Start.floor_scale (tr.size.symm ▸ p)
      (P.hsep _ _ e.property.2.1 e.property.2.2 0 (by simpa only [tr.zero] using
        (show (0:ℝ) ∈ Icc (0:ℝ) P.t₁ from ⟨le_rfl,tr.nn⟩))) (norm_nonneg _)
  rw [tr.size] at low
  exact ⟨low,locate p ⟨(Real.rpow_le_rpow_of_exponent_le p (by norm_num :
    (-3:ℝ) ≤ -(1/3))).trans low,(min_le_left ..).trans
      (Real.one_le_rpow p (by norm_num))⟩⟩

lemma selected {p : Address l} {i : Bin n} (has : ∃ h, Matches a p h) :
    plan r B U bM L l n a ((Fintype.equivFin (Slot l n)) (p,i)) =
      bid has.choose B U bM L l (2*bin n i) := by
  simp only [plan,Equiv.symm_apply_apply,response]
  exact dite_eq_left has

include num run pb pr lic ok bm fund tg source paid m bf in
lemma carry (v : surge r B A b₀ η k hn hc) :
    (file (plan r B U bM data.field (VelocityTest.limit r k η) n) B U A θ).Admits
      B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,Y,S,e,g,cy,sub,loss,u,fin⟩ := v
  obtain ⟨p,idx⟩ := locates (l:=VelocityTest.limit r k η) (size g.done.2.2.2.1 g.done.2.2.2.2.1) u.mem
  obtain ⟨low,i,down,up⟩ := locate_scale paid.pn pr.pref e
  let j := (Fintype.equivFin (Slot (VelocityTest.limit r k η) n)) (p,i)
  refine enroll g j ?_
  intro H a eq _ vc
  subst Y
  have card : Fintype.card a.J.verts ≤ VelocityTest.limit r k η :=
    Route.inside_size g.done.2.2.2.2.1
  have has : ∃ h, Matches a p h := by
    obtain ⟨h,h₀⟩ := Mount.exists_attached num vc u run.panel.pos
    exact ⟨h,(matches_iff idx h).mpr h₀⟩
  have tt : plan r B U bM data.field (VelocityTest.limit r k η) n a j =
      bid has.choose B U bM data.field (VelocityTest.limit r k η) (2*bin n i) :=
    selected (i:=i) has
  rw [tt]
  exact bid_ok num vc run pb lic ok u g bm fund tg source paid m fin loss bf cy sub
    ((matches_iff idx _).mp has.choose_spec) card low up
    (mul_le_mul_of_nonneg_left down (by norm_num))

end
end CoulombR3.Section3.NearAngle
