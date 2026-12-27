import CoulombR3.Section3.WindowSubtract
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

variable (narrow : p.lamStar < mu₁/10^6)
    (double : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (cheap : Section3.weight B A f < (n:ℝ)^(-alpha0))
    (cut : removed a = some (name f))

def premium (r : Coordinates.Range) (p : LocalTestParams) := debt r+p.lamStar

include num vc pair hit tr in
lemma charge_general {x : ℝ}
    (hold : x = 0 ∨ (x = mu₁ ∧ Two (a.J.map H.hom)
      (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))) :
    debit B A hn hc a * Section3.weight B A f ≤
      (n:ℝ)^(premium r p-x) * (Section3.weight B A e)⁻¹ := by
  have z : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have pn := zero_lt_one.trans z
  have ep := (Real.rpow_pos_of_pos pn _).trans_le hit.big
  have fp := (Real.rpow_pos_of_pos pn _).trans_le pair.enough
  let M := Real.logb n (Section3.weight B A e)
  have id : (n:ℝ)^M = Section3.weight B A e := Real.rpow_logb pn z.ne' ep
  have g₀ : coarse r H a.mode < M := by
    have v := num.high a
    norm_num [mu₁] at v
    by_contra! u
    exact (Real.rpow_lt_rpow_of_exponent_lt z (by linarith [num.pos] : M < 3/10)).not_ge
      (hit.big.trans_eq id.symm)
  have b : debit B A hn hc a ≤ (n:ℝ)^(penalty B A f+debt r-(M+x)) := by
    rcases hold with h|⟨h,t⟩
    · rw [h,add_zero]
      exact one_edge vc tr.pos g₀ pair.first (id.trans (name_cost B A hn hc e).symm).le pair.loss
    rw [h]
    exact two_edges vc tr.pos (by linarith [num.high a,num.pos]) g₀ pair.first
      (id.trans (name_cost B A hn hc e).symm).le t pair.loss
  have t : (n:ℝ)^penalty B A f * Section3.weight B A f ≤ (n:ℝ)^p.lamStar :=
    discount z fp (hit.low _ pair.adj) (by linarith [p.hlam_pos,p.hlamStar_lo])
  refine (mul_le_mul_of_nonneg_right b fp.le).trans ?_
  rw [show penalty B A f+debt r-(M+x) = (debt r-x-M)+penalty B A f by ring, Real.rpow_add pn, mul_assoc]
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
  rw [←Real.rpow_add pn,←id,←Real.rpow_neg pn.le,←Real.rpow_add pn]
  unfold premium; congr 1; ring

def Quick (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (a : Route r H) (f : LocalEdge P) :=
  (Section3.weight B A f < (n:ℝ)^(-alpha0) ∧ removed a = some (name f)) ∨
    Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)

include num vc pair hit tr in
lemma charge_quick (q₁ : Quick r B A hn hc a f) :
    debit B A hn hc a * Section3.weight B A f ≤
      (n:ℝ)^(premium r p-alpha0) * (Section3.weight B A e)⁻¹ := by
  have pn := zero_lt_one.trans_le tr.old
  have ep := (Real.rpow_pos_of_pos pn _).trans_le hit.big
  rcases q₁ with ⟨v,c⟩|t
  · have fp := (Real.rpow_pos_of_pos pn _).trans_le pair.enough
    refine (mul_le_mul (no_second num vc tr hit pair c) v.le fp.le (by positivity)).trans ?_
    rw [mul_right_comm,←Real.rpow_add pn]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le tr.old ?_) (by positivity)
    unfold premium;linarith [p.hlamStar_lo,p.hlam_pos]
  refine (charge_general num vc tr hit pair (.inr ⟨rfl,t⟩)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le tr.old ?_) (by positivity))
  exact sub_le_sub_left (by norm_num [alpha0,beta0,gamma0,mu₁]) _

end
end CoulombR3.Section3.WindowTest
