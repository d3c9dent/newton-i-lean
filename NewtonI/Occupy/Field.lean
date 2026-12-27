import NewtonI.Occupy.Radius

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

open NewtonI.Anchor (wallet mu₀ mu_gap nu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve reward trace_reward)
variable (m : Physical.Matches bg A A.n) (st : P.Stopped) (tr : P.traceSize) (li : P.light)
   (small : P.G.w e ≤ P.N^μ)
   (ha : P.passing e) (sh : P.G.θ e ≤ 1)
open scoped Sym2


open NewtonI.Timing
open CoulombR3.Section3.Coordinates.Replay
variable {D : Full A.n} {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
  (r : Room bg P μ)

lemma ends (h : key e = s(i,j)) : (e.l = i ∧ e.r = j) ∨ (e.l = j ∧ e.r = i) :=
  Sym2.eq_iff.mp h

lemma touch (h : key e = s(i,j)) (a : i ∈ S) (b : j ∈ S) : e.l ∈ S ∧ e.r ∈ S := by
  rcases ends h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

lemma passage_ne (h : key e = s(i,j)) : i ≠ j := by
  rcases ends h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.ne
  exact e.ne.symm

lemma opposite (P : Trial A) (i j : Fin A.n) (t : ℝ) :
    P.P.r j i t = P.P.r i j t ∧ ‖P.P.v j i t‖ = ‖P.P.v i j t‖ ∧
      P.P.qAt j i t = P.P.qAt i j t := by
  have d : P.P.r j i t = P.P.r i j t := norm_sub_rev _ _
  have a : ‖P.P.v j i t‖ = ‖P.P.v i j t‖ := norm_sub_rev _ _
  refine ⟨d,a,?_⟩
  change min 1 (P.P.r j i t + ‖P.P.v j i t‖ + Real.sqrt (((A.n:ℝ)*P.P.r j i t)⁻¹)) =
    min 1 (P.P.r i j t + ‖P.P.v i j t‖ + Real.sqrt (((A.n:ℝ)*P.P.r i j t)⁻¹))
  rw [d,a]

lemma transport (P : Trial A) (h : key e = s(i,j)) (t : ℝ) :
    P.P.r i j t = P.P.r e.l e.r t ∧ ‖P.P.v i j t‖ = ‖P.P.v e.l e.r t‖ ∧
    P.P.qAt i j t = P.P.qAt e.l e.r t := by
  rcases ends h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  exact opposite .. 

namespace Field
variable (d₁ : Field bg P μ S o)
include d₁

lemma no_binary (b : e.l ∈ S ∨ e.r ∈ S) : ¬P.P.tiny e := by
  by_cases h : some e = o
  · exact (d₁.apex _ h.symm).2.pair.2
  exact d₁.room.calm (d₁.edge _ b h)

lemma calm (a : i ∈ S) : P.calm i := by
  intro e h p
  by_cases y : some e = o
  · exact (d₁.apex _ y.symm).2.shallow.not_ge p.2
  have b : e.l ∈ S ∨ e.r ∈ S := h.elim (fun v => .inl (v ▸ a)) (fun v => .inr (v ▸ a))
  exact (d₁.room.shallow (d₁.edge _ b y) p.1.1).not_ge p.2

lemma isolate (a : e.l ∈ S ∧ e.r ∈ S) (m : some e ≠ o)
    (ex : ∀ g, o = some g → e.Adj g → FirstRange P g ∨ Fast P e g) :
    TightEdge P e := by
  have w := d₁.edge _ (.inl a.1) m
  have v := d₁.room.beginning w
  have iso : P.G.isolated P.L e := by
    refine by_initial_shell fun f z => ?_
    by_cases y : some f = o
    · obtain ⟨b,c⟩ := d₁.apex _ y.symm
      rcases ex _ y.symm z with h|h
      · exact h.trans ((Real.rpow_le_rpow_of_exponent_le P.one
          (by rw [b];norm_num [iota,mu₁] : 1/2-iota ≤ 1/2-2*μ)).trans v)
      exact d₁.room.fast b c h
    have t : f.l ∈ S ∨ f.r ∈ S := by
      rcases z.2 with (h|h)|(h|h)
      · exact .inl (h ▸ a.1)
      · exact .inr (h ▸ a.1)
      · exact .inl (h ▸ a.2)
      exact .inr (h ▸ a.2)
    exact (d₁.edge f t y).trans ((Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [d₁.room.bound] : μ ≤ 1/2-2*μ)).trans v)
  exact ⟨⟨iso,d₁.room.calm w⟩,d₁.room.shallow w iso⟩

lemma velocity (a : i ∈ S) (b : j ∈ S) (h : t ∈ P.P.J) :
    ‖P.P.v i j t‖ ≤ 2 * P.Cvel := by
  rw [two_mul]
  exact (norm_sub_le (P.P.V i t) (P.P.V j t)).trans
    (add_le_add (P.calm_speed d₁.room.ready.stop d₁.room.light (d₁.calm a) h)
      (P.calm_speed d₁.room.ready.stop d₁.room.light (d₁.calm b) h))
end Field


end
end NewtonI.TwoChords.Residence
