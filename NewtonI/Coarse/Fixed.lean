import NewtonI.Coarse.Reference

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

open Rough
variable {n : ℕ}

abbrev radius₀ (bg : Physical.Background) {err : ℝ} (h : 0 < err) := 2*rangeX bg h

def fixedMass (ch : FixedChoice bg err h₀) (a : ℝ) :=
  let R := radius₀ bg h₀
  let W := 32 * Binary.responseConstant bg.T bg.H 0
  max 1 (max (constantFee R bg.T W / ch.A₀)
    (FreePin.Z 1 (R+4) * refCost a bg.T (R+4)))

structure Fees (ch : FixedChoice bg err h₀) (a : ℝ) (n : ℕ) : Prop where
  loc : LocalFee n (allowance bg n) a bg.T ch.A₀
  rad : radius₀ bg h₀ ≤ allowance bg n
  z : FreePin.Z 1 (radius₀ bg h₀ + 4) ≤ Rough.cap n
  mass : fixedMass ch a ≤ Rough.cap n
  large : 1 ≤ Rough.cap n

lemma fees (ch : FixedChoice bg err h₀) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Fees ch a n := by
  have f := up bg
  have g := Rough.cap_grows.comp tendsto_natCast_atTop_atTop
  filter_upwards [large bg, f.eventually_ge_atTop unitBallVolumeR3,
    f.eventually_ge_atTop (Real.log 2)⁻¹, f.eventually_ge_atTop a⁻¹,
    f.eventually_ge_atTop bg.T⁻¹, f.eventually_ge_atTop ch.A₀⁻¹,
    f.eventually_ge_atTop (radius₀ bg h₀), g.eventually_ge_atTop (FreePin.Z 1 (radius₀ bg h₀ + 4)),
    g.eventually_ge_atTop (fixedMass ch a),g.eventually_ge_atTop 1] with n u v l r s t w z m b
  exact ⟨⟨u.1,v,u.2,l,ha,bg.hT,ch.hA,r,s,t⟩,w,z,m,b⟩

def Fees.kit (f : Fees ch a n) (ha : a ≤ bg.T) (U : Predict.System) : Kit where
  Tbar := a
  T := bg.T
  R := Rough.cap n
  C := Rough.cap n
  M := fixedMass ch a
  D := Rough.cap n
  U := U
  early := f.loc.left
  span := ha
  radius := zero_lt_one.trans_le f.large
  bound := f.large
  mass := le_max_left .. 
  density := f.large

lemma Fees.certified (f : Fees ch a n) (ha : a ≤ bg.T) (U : Predict.System)
    {data : RoughFieldData a bg.T} (fits : Rough.Fits data n) :
    Certified (f.kit ha U) data n :=
  ⟨fits,le_rfl,le_rfl,le_rfl,f.mass⟩

lemma Fees.raw (f : Fees ch a A.n) (b : PrefixOK P ch C₀) (m : Physical.Matches bg A A.n)
    (back : P.P.a.a = a) :
    roughCost (priceData A bg ch a) (capD A) ≤ Rough.cap A.n ∧
    ceilingR (priceData A bg ch a) ≤ Rough.cap A.n := by
  have s := Trial_price_sound b m
  rw [back] at s
  have l := f.loc
  rw [← m.2.1] at l
  have u := l.large
  have r := u.unit (zero_le_one.trans s.radius) f.rad
  have h := u.unit (zero_le_one.trans A.b1) (b_le b.choice)
  have d := u.unit (by exact (Real.rpow_pos_of_pos u.pos (df bg err)).le) (depth_le b.choice)
  have v := (u.fixed (a:=32) (by norm_num) (by norm_num)).mul
    (u.unit (pow_nonneg A.bp.le _) (boost_le b.choice m))
  obtain ⟨i,j⟩ := tariff_bound l s r h d v
  exact ⟨absorb u.ge i (by decide),absorb u.ge j (by decide)⟩

end
end NewtonI.Coarse
