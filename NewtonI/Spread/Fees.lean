import NewtonI.Spread.LagPower

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {b u₁ u₂ v₁ v₂ : ℝ} {i j l p : ℕ} {u' v' : ℝ≥0∞}

open NewtonI.Tree (PriceData priceData ceilingR floorCoeff boost capD rangeX)
open CoulombR3.Section3.Spread (count)
variable {F : PriceData}

def heightCap (bg : Background) := seedLimit bg + 1
def roomR (bg : Background) (b : ℝ) := standby bg b+bg.M
def roomC (bg : Background) (b W : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) :=
  let E := Layout.coverSize W (closeFee bg b)
  max 6 (max E (max (widen B L E) (2*tall W)))

lemma gates_of (bg : Background) (b : ℝ) (h : 1 ≤ W) (B : Coarse.Kit) (L : RoughSpatialField) :
    Layout.Gates B L (roomC bg b W B L) (Layout.coverSize W (closeFee bg b)) W := by
  unfold roomC
  dsimp
  refine ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  unfold Layout.coverSize
  linarith only [h,close_nn bg b]

structure Fixed (ch : FixedChoice bg err h₀) (a₀ b : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) : Prop where
  lag : LagFixed B L (heightCap bg) b
  base : Bound b (2*rangeX bg h₀) 1
  a : Bound b a₀⁻¹ 1
  T : Bound b bg.T⁻¹ 1
  unitFee : Bound b ch.A₀⁻¹ 1
  mass : Bound b bg.M 1
  field : Bound b bg.E 1
  climb : Bound b (2+climb bg (seedLimit bg)) 1
  multiplier : Bound b (3*((seedLimit bg:ℝ)+1)+2) 1
  tests : Bound b (2*trials (Tree.scaleRange bg h₀)) 1

lemma fixed (ch : FixedChoice bg err h₀) (a₀ : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) :
    ∀ᶠ b : ℝ in atTop, Fixed ch a₀ b B L := by
  have f (v : ℝ) : ∀ᶠ b : ℝ in atTop, Bound b v 1 := by
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop |v|] with b m h
    exact .fixed m h
  filter_upwards [lag_fixed B L (heightCap bg),f (2*rangeX bg h₀),f a₀⁻¹,f bg.T⁻¹,
    f ch.A₀⁻¹,f bg.M,f bg.E,f (2+climb bg (seedLimit bg)),f (3*((seedLimit bg:ℝ)+1)+2),
    f (2*trials (Tree.scaleRange bg h₀))] with b l r j t i x y z d s
  exact ⟨l,r,j,t,i,x,y,z,d,s⟩

lemma literal (h : 32 ≤ b) {x : ℝ} (m : |x| ≤ 32) : Bound b x 1 :=
  .fixed (by linarith) (m.trans h)

lemma tall_bound (h : 32 ≤ b) (w : Bound b W 3) : Bound b (tall W) 8 :=
  (w.add (literal h (x:=8) (by norm_num))).pow 2

lemma Fixed.rooms (g : Fixed ch a₀ b B L) (w : Bound b W 3) :
    Bound b (roomC bg b W B L) 16 ∧ Bound b (roomR bg b) 8 := by
  have h := g.lag.scale
  have o := literal h (x:=1) (by norm_num)
  have d := literal h (x:=2) (by norm_num)
  have r := literal h (x:=4) (by norm_num)
  have st : Bound b (standby bg b) 6 :=
    g.climb.mul (((o.add ((Bound.base o.large).pow 2)).add g.mass).add g.field)
  have e := (d.mul (w.add r)).add (d.mul (g.multiplier.mul st))
  have u := e.add (g.lag.speed.mul (g.lag.speed.mul (d.mul e)))
  have c := (literal h (x:=6) (by norm_num)).maximum
    (e.maximum (u.maximum (d.mul (tall_bound h w))))
  exact ⟨c.weak (by decide),(st.add g.mass).weak (by decide)⟩

lemma Fixed.feeBound (g : Fixed ch a₀ b B L) (w : Bound b W 3)
    (log : Bound b (Real.log N) 1) :
    Bound b (fee N bg.T a₀ ch.A₀ W) 11 := by
  have h := g.lag.scale
  have o := literal h (x:=1) (by norm_num)
  have d := literal h (x:=2) (by norm_num)
  have r := literal h (x:=4) (by norm_num)
  have f := ((o.add (w.div g.a)).add (((d.div g.T).mul w).add r)).div g.unitFee
  exact (o.add (f.mul log)).weak (by decide)

lemma Fixed.volume (g : Fixed ch a₀ A.b B L) (m : Physical.Matches bg A A.n)
    (log : Bound A.b (Real.log A.n) 1) :
    Bound A.b (volumeFee (priceData A bg ch a₀) (capD A)) (2*bg.p+50) := by
  have h := g.lag.scale
  have o := literal h (x:=1) (by norm_num)
  have y := Bound.base o.large
  have f : Bound A.b (capD A) (1+2*bg.p) := by
    have eq : Physical.Prefix.profilePower A = bg.p := matches_profile m
    rw [capD,eq]
    exact (literal h (x:=32) (by norm_num)).mul ((y.pow (2*bg.p)).weak (by omega))
  have p := (o.add (y.pow 2)).pow 8
  have z := (o.add y).mul (o.add f)
  have u := g.feeBound (g.base.add (y.pow 2)) log
  have v := g.feeBound (g.base.weak (by decide : 1 ≤ 3)) log
  unfold volumeFee Tree.boost ceilingR
  simp only [priceData,m.2.1]
  exact (((p.mul z).mul u).add v).weak (by omega)


end
end NewtonI.Spread

