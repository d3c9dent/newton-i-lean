import CoulombR3.Section3.SpeedSeen
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

def repeated (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) : Mark :=
  fun {_} {P} _ _ => ∃ e f : LocalEdge P, e.Adj f ∧
    P.N^(1-3*r.p.sigma) ≤ Wt f B.T B.Tbar A univ P.t₁ ∧
    P.N^(-r.p.a/2) ≤ Dt e B.Tbar univ P.t₁ ∧
    P.N^(-(1/1000:ℝ)) ≤ Rt e B.T B.Tbar A P.t₁

include tr in
lemma d_total (lg : logOK p A P.N) (pay : P.N^(-p.a/2) ≤ Dt e B.Tbar univ P.t₁) :
    P.N^(-p.a) ≤ Section3.weight B A e := by
  rw [Dend _ _ tr.nn] at pay
  have m := pay.trans (Sync.dstar_le e tr.zero B.hT B.hTbar tr.pos tr.three tr.time)
  rw [←tr.bill]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN (p.a/2))
  rw [←Real.rpow_add P.hN,show p.a/2 + -p.a= -p.a/2 by ring]
  exact m.trans (mul_le_mul_of_nonneg_right lg measureReal_nonneg)

lemma high_sigma (p : LocalTestParams) : 7/10 < 1-3*p.sigma ∧ 4*p.sigma < 7/10 := by
  have h := p.hlam_lt;norm_num at h
  unfold LocalTestParams.sigma; constructor <;>linarith

include tr in
lemma small_partner (pre : r.Prefixes B A P) (adj : e.Adj f)
    (hf : P.N^(1-3*r.p.sigma) ≤ Section3.weight B A f) :
    Section3.weight B A e ≤ P.N^(4*r.p.sigma) := by
  have p := P.hN
  have pos : 1 ≤ P.N := by linarith [tr.three]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e₁,_⟩ := pre.first
  have g := e₁ e f adj
  change Pins.weight B A e * Pins.weight B A f ≤ _ at g
  rw [tr.bill,tr.bill] at g
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos p (1-3*r.p.sigma))
  rw [←Real.rpow_add p]
  have nn : 0 ≤ Section3.weight B A e := by rw [← tr.bill e]; exact measureReal_nonneg
  exact ((mul_le_mul_of_nonneg_left hf nn).trans g).trans (Real.rpow_le_rpow_of_exponent_le pos
    (by unfold LocalTestParams.sigma;linarith [r.p.hdelta_lt,r.p.hlam_pos]))

lemma a_small (p : LocalTestParams) : 2*p.a ≤ alpha0 ∧ p.a ≤ 6/5 := by
  have l := p.hlam_lt
  rw [p.a_eq]
  norm_num [alpha0,beta0,gamma0] at l ⊢
  constructor <;> linarith

structure Retry (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ)
    (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (I₀ D : Full n)
    (e f : LocalEdge P) : Prop where
  grown : Grown r B A b₀ η k (labels hn hc) I₀ D
  meet : name e ∈ D.edgeSet
  pair : name f ∈ D.edgeSet
  peak : (n:ℝ)^(1-3*r.p.sigma) ≤ Section3.total B A (labels hn hc) (name f)
  small : Section3.weight B A e ≤ P.N^(4*r.p.sigma)
  out : P.N^(-(1/1000:ℝ)) ≤ Rt e B.T B.Tbar A P.t₁
  bill : Reduction.loss n (Section3.total B A (labels hn hc)) D ≤ r.p.a+debt r

include run pr in
lemma retry (lg : logOK r.p A n) (hit : repeated r B A hn hc) :
    ∃ I₀ D e f, Retry r B A b₀ η k hn hc I₀ D e f := by
  obtain ⟨e,f,a,v,d₁,out⟩ := hit
  have z := track run.panel.pos pr
  have f₁ := v.trans (wt_le z f univ)
  have small := small_partner z pr.pref a f₁
  have e₁ := d_total z (p:=r.p) (by rwa [z.size]) d₁
  rw [z.size] at e₁ f₁
  have one := (Real.one_le_rpow z.old
    (show 0 ≤ 1-3*r.p.sigma by linarith [(high_sigma r.p).1])).trans f₁
  obtain ⟨I,c,m₁,m₂,h₁⟩ := pair_seed hn hc a k r.p.a r.p.a_pos.le
    (a_small r.p).2 (B:=B) (A:=A) e₁ ((Real.rpow_le_one_of_one_le_of_nonpos z.old
    (neg_nonpos.mpr r.p.a_pos.le)).trans one) (.inr one)
  obtain ⟨D,g⟩ := run.ready.grow run.panel.pos pr I c
  exact ⟨I,D,e,f,g,sub_edge g.done.2.2.1 m₁,sub_edge g.done.2.2.1 m₂,
    by rw [name_cost]; exact f₁,small,out,g.cost (by linarith [r.ha])⟩

end
end CoulombR3.Section3.VelocityTest
