import NewtonI.Speed.Fibre

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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

lemma raw (f : Coarse.Fees ch a A.n) (b : PrefixOK P ch C₀) (m : Physical.Matches bg A A.n)
    (back : P.P.a.a = a) :
    roughCost (priceData A bg ch a) (capD A) ≤ (allowance bg A.n)^300 := by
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
  exact i.bound

def Fine (ch : FixedChoice bg err h₀) (a : ℝ) (n : ℕ) :=
  Coarse.Fees ch a n ∧ FreePin.Z 1 (radius₀ bg h₀+4) ≤ allowance bg n

lemma fine (ch : FixedChoice bg err h₀) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, Fine ch a n :=
  (Coarse.fees ch ha).and ((Coarse.up bg).eventually_ge_atTop _)

abbrev law (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) (t : Pass bg h₀ H)
    (j : Core t.q t.J) := Tree.laws (Seed.fees Q ch a t) j.val

structure Sheet (Q : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ)
    (t : Pass bg h₀ H) : Prop where
  cal : Calibrated ch Mp C₀ a A.n
  good : Fine ch a A.n
  m : Physical.Matches bg A A.n
  price : PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q ∅ (tags t) a

variable (l : Sheet Q ch Mp C₀ a t)
include l

lemma Sheet.pre : PrefixOK Q ch C₀ := by
  obtain ⟨_,_,b⟩ := l.price.atTime
  exact b.toPrefixOK

lemma Sheet.control : LawBounds A bg (priceData A bg ch a) t.q (tags t) (Seed.fees Q ch a t) :=
  price_control Q l.pre l.m l.price.back (rate_band bg t.cut) l.cal.room₀ t.q (tags t)

lemma Sheet.sound : (priceData A bg ch a).Sound := by
  rw [←l.price.back]
  exact Trial_price_sound l.pre l.m

lemma Sheet.slow (m : j.val ∈ tags t) :
    law Q ch a t j univ ≤ power A.n (-(2:ℝ)/3+15*nu bg) := by
  refine (l.control j.val).mass.trans_eq ?_
  rw [massLimit,ite_eq_left m,neg_div];rfl

lemma Sheet.mass (j : Core t.q t.J) :
    law Q ch a t j univ ≤ ENNReal.ofReal (fixedMass ch a) := by
  have b := l.m
  have eq : (priceData A bg ch a).T = bg.T := b.2.1
  refine (l.control j.val).mass.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold massLimit
  split_ifs
  · exact (Real.rpow_le_one_of_one_le_of_nonpos Q.one (by linarith only [nu_short bg])).trans
      (le_max_left ..)
  · rw [eq]
    exact (le_max_right ..).trans (le_max_right ..)
  · rw [eq,Physical.Prefix.profileConst,b.2.1,b.2.2.1]
    exact (le_max_left ..).trans (le_max_right ..)

lemma Sheet.fin (j : Core t.q t.J) : IsFiniteMeasure (law Q ch a t j) :=
  ⟨(l.mass _).trans_lt ENNReal.ofReal_lt_top⟩

lemma Sheet.density (h : j.val ∉ tags t) :
    roughLimit A (priceData A bg ch a) t.q (tags t) (nu bg) j.val ≤ Q.N^(300*nu bg) := by
  rw [roughLimit,ite_eq_right h]
  have b : (allowance bg A.n)^300 = Q.N^(300*nu bg) := by
    change (Q.N^nu bg)^300 = _
    rw [←Real.rpow_mul_natCast Q.nn.le];congr 1;push_cast;ring
  rw [←b]
  split
  · exact l.good.2.trans (le_self_pow₀ (Real.one_le_rpow Q.one (nu_pos bg).le) (by decide))
  exact raw l.good.1 l.pre l.m l.price.back


end
end NewtonI.Speed

