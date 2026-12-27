import CoulombR3.Section3.WindowDelete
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
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

abbrev RowKey (H : Full n) := (H.verts × H.verts) × (H.verts × H.verts) × Bin n × Fin 3

def rowCount (H : Full n) := Fintype.card (RowKey H)

lemma rows (p : 0 < θ) : ∀ᶠ n in atTop, Specification.Modest (n:=n) 16 θ rowCount := by
  have z := (Mild.bins.mul (Mild.const (show (3:ℝ≥0∞) ≠ ⊤ by finiteness))) θ p
  filter_upwards [z] with n h
  have t := ENNReal.toReal_mono (show power n θ ≠ ⊤ from ENNReal.ofReal_ne_top) h
  have r₁ : (count n:ℝ) * 3 ≤ (n:ℝ)^θ := by
    simpa only [FirstEquality.power, ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) θ),ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] using t
  intro H
  let x := Fintype.card H.verts
  have q : (x:ℝ)^4 ≤ 16^x := by
    have h₀ : (x:ℝ) ≤ 2^x := by exact_mod_cast (Nat.lt_two_pow_self (n:=x)).le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg x) h₀ 4).trans_eq ?_
    rw [←pow_mul,mul_comm, pow_mul];norm_num
  simp only [rowCount,RowKey,Bin,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (le_of_eq ?_) (mul_le_mul q r₁ (by positivity) (by positivity))
  dsimp [x];ring

def attach (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (l : ℕ) (x y : Fin n) (Q : ℝ) : Test a :=
  if h : ∃ h : Mount a, VelocityTest.code a h.left = x ∧ VelocityTest.code a h.right = y then
    bid h.choose B U bM L l Q
  else ⟨Seat.zero a,fun _ => 0,measurable_const⟩

def selectRow (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (p : LocalTestParams) (A : ℝ) (l : ℕ)
    (j : RowKey H) : Test a :=
  let x := j.1.1.val
  let y := j.1.2.val
  let Q := 2*bin n j.2.2.1
  if j.2.2.2 = 0 then selectTree a B U p A Q s(x,y) s(j.2.1.1.val,j.2.1.2.val)
  else if j.2.2.2 = 1 then selectQuick a B U p A Q s(x,y)
  else attach a B U bM L l x y Q

def book (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (L : RoughSpatialField) (p : LocalTestParams) (A θ : ℝ) (l n : ℕ) :
    Book (n:=n) r rowCount :=
  fun j => VelocityTest.safe
    (selectRow j.1.2 B U bM L p A l ((Fintype.equivFin (RowKey j.1.1)).symm j.2)) B U A θ

def assignRow (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (H : Full n) (idx : Fin (rowCount H)) : Option (usable B A e) :=
  let v := ((Fintype.equivFin (RowKey H)).symm idx).2.1
  let f := labels hn hc s(v.1.val,v.2.val)
  if h : f ∈ usable B A e then some ⟨f,h⟩ else none

end
end CoulombR3.Section3.WindowTest
