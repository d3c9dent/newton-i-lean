import NewtonI.Anchor.Price

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2
open NewtonI.Coarse (phaseAt)
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
open NewtonI.Predict (depth)
def reach (A : Cover.Family) (L : RoughSpatialField) (fixed : Bool) :=
  let U := shell A.M A.D.B.Emax A.b fixed
  max 1 (max (phaseCap A.D.B U) (2*U + L.bound))

lemma reach_one (A : Cover.Family) (L : RoughSpatialField) (fixed : Bool) :
    1 ≤ reach A L fixed := le_max_left .. 

def followAt (A : Cover.Family) (D : ℝ) (fixed : Bool) (s : ℝ) (x : Pair) :=
  follow A.D.B A.n (radius A.n D fixed) s x

namespace Mount

structure Accurate (h : Mount t₁) (B : Coarse.Kit) (L : RoughSpatialField) (fixed mode : Bool)
    (P : Trial A) (Y : ℝ → Pair) (p : Core t₁.q t₁.J → RoughPin) : Prop where
  close : ∀ i t, t ∈ Icc (-B.Tbar) P.P.s →
    ‖h.walk B L Y p i t - phaseAt P (code t₁ i) t‖ ≤ price bg A.b P.N mode
  small : price bg A.b P.N mode < secondary P.N
  bounded : ∀ i t, t ∈ B.interval → ‖h.walk B L Y p i t‖ ≤ reach A L fixed

lemma injective_code (a : Route r H) : Injective (code a) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

include pic att o in
theorem accurate [Short B] (w : Mild P e fixed) (g : Ready bg P)
    (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
    (ini : InitMode P bg e s x mode) (hs : s ∈ P.P.J)
    (b : ‖x-recorded P e s‖ ≤ primary P.N) :
    h.Accurate B L fixed mode P (followAt A (depth P) fixed s x) (focus t₁.J z₀).1 := by
  let Y := followAt A (depth P) fixed s x
  let ps := (focus t₁.J z₀).1
  have a := g.toStable
  have f := pic.guard.2.1
  have j := anchor_pair o f a w ini hs b
  have t₀ : -1 ≤ -B.Tbar := neg_le_neg (B.span.trans (shortTime B))
  have pe (t) (ht : t ∈ Icc (-B.Tbar) P.P.s) :
      ‖Y t - actualPair P e t‖ ≤ 2*due bg A.b P.N mode :=
    j.2.2 t ⟨t₀.trans ht.1,ht.2⟩
  have act : h.Tracks B P (code t₁) Y (reserve P.N) (2*due bg A.b P.N mode) := by
    constructor
    · intro t ht
      rw [att.1]; exact (norm_fst_le (Y t - actualPair P e t)).trans (pe t ht)
    · intro t ht
      rw [att.2]; exact (norm_snd_le (Y t - actualPair P e t)).trans (pe t ht)
    intro i hi t ht
    apply o.walk f a (code_mem t₁ i) _ ht
    rw [Physical.Edge.touch,←att.1,←att.2]
    exact fun r => r.elim (fun eq => hi.1 (injective_code t₁ eq))
      (fun eq => hi.2 (injective_code t₁ eq))
  have fine (i) (t) (ht : t ∈ Icc (-B.Tbar) P.P.s) :
      ‖h.walk B L Y ps i t - phaseAt P (code t₁ i) t‖ ≤ price bg A.b P.N mode := by
    refine (h.transport pr fld act (close pic att o a fld back)
      (mul_nonneg (by norm_num) ((primary_nn P).trans (a.due_ge mode))) (primary_nn P)
      (Real.rpow_nonneg P.nn.le _) i t ht).trans (g.affordable _ ?_ mode)
    exact (path_short t₁.twigs h.left i).le.trans (Route.inside_size pic.guard.2.2.2)
  refine ⟨fine,a.price_lt mode,?_⟩
  intro i t ht
  have v : ‖Y t‖ ≤ reach A L fixed :=
    (j.1 t (t₀.trans ht.1)).trans ((le_max_left ..).trans (le_max_right ..))
  change ‖h.walk B L Y ps i t‖ ≤ _
  by_cases l : i = h.left
  · rw [l,h.walk_left]; exact (norm_fst_le _).trans v
  by_cases r : i = h.right
  · rw [r,h.walk_right]; exact (norm_snd_le _).trans v
  have fi : h.free i := ⟨l,r⟩
  have z := fine i 0 ⟨B.zero.1,P.P.origin⟩
  rw [h.walk_free fi,phaseAt,max_self,show castPin 0 = id by ext <;> simp [castPin],id_eq] at z
  rw [h.walk_free fi]
  refine (Frame.smooth_bounded L _ ht).trans (le_trans ?_
    ((le_max_right ..).trans (le_max_right ..)))
  have u := o.bounded f a w (code_mem t₁ i) P.P.zero
  exact add_le_add (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
    ((add_le_add (z.trans (a.price_one mode)) le_rfl).trans ((add_comm ..).le.trans u)))
      (by norm_num)) le_rfl

end Mount

end
end NewtonI.Anchor
