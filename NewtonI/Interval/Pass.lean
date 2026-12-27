import NewtonI.Interval.One

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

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
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

open NewtonI.Speed (Marker)
variable {menu : Menu A bg h₀ k} {own : Owners A.n bg h₀ k (Physical.Edge A.n)}

variable (vc : Agrees P t₁) (ap : PrefixOK P ch C₀)
    (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

variable {S₁ : Set (Inside t₁)}
open NewtonI.Speed (localLaw)

open CoulombR3.Section3.WindowTest (Ring)
open NewtonI.Chord.Pivot (Tight Triangle)
open NewtonI.Chord.Actual (ClearPin Visible)
variable {w₁ : t₁.J.verts × t₁.J.verts}
    (bridge : Ring t₁.J (key f) → P.N^(-alpha0) ≤ P.G.w f)
    (dark : ¬Two (subgraph t₁) P.eventW (P.N^mu₁))

open NewtonI.Near (ReadyAt readyB reserve reserve_ok reserve_stamp pick pick_pair Couple)
open NewtonI.Chord (indicator indicator_m)


lemma weak_cut (P : Trial A) (f : Physical.Edge A.n) (J : H.coe.Subgraph) :
    ∃ d : Option (Sym2 J.verts), CutOK P J d ∧
      ((P.G.w f < P.N^(-alpha0) ∧ d.map (onEdges J) = some (key f)) ∨
       (d = none ∧ (Ring J (key f) → P.N^(-alpha0) ≤ P.G.w f))) := by
  by_cases b : Ring J (key f) → P.N^(-alpha0) ≤ P.G.w f
  · exact ⟨none,fun _ r => by contradiction,.inr ⟨rfl,b⟩⟩
  push Not at b
  obtain ⟨⟨j,cy,eq⟩,small⟩ := b
  change onEdges J j = key f at eq
  refine ⟨some j,?_,.inl ⟨small,congrArg some eq⟩⟩
  rintro e eq'
  obtain rfl := Option.some.inj eq'
  refine ⟨cy,?_⟩
  change P.eventW (embedEdge H (embedEdge J j)) ≤ _
  rw [←onEdges_eq,eq,Near.price_key]
  exact small.le.trans (Real.rpow_le_rpow_of_exponent_le P.one
    (by have := P.L.hlam_pos;norm_num [alpha0,beta0,gamma0];linarith))

lemma soft_cut (s : Stop.Usable P ch C₀ C)
    (lt : P.G.w f < P.N^(-alpha0)) (sel : removed t₁ = some (key f)) : Soft P t₁ := by
  intro j h
  rw [NewtonI.Spread.removed,h,Option.map_some] at sel
  rw [←onEdges_eq,Option.some.inj sel,from_key]
  have z : (P.G.path f).Z ≤ P.N^P.L.nu := (P.zLog f).trans (P.sizes s.stop).log
  refine (P.star_le_Z_weight (e:=f)).trans ((mul_le_mul z lt.le (P.G.ww _).le
    (Real.rpow_nonneg P.nn.le _)).trans ?_)
  rw [←Real.rpow_add P.nn,L_spec s.toPrefixOK]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  change nu bg + -alpha0 ≤ -(testParams bg).a / 2
  rw [test_a]
  have u := alpha_room bg
  unfold lamStar at u
  linarith only [u,nu_small bg,lam_pos bg]

theorem cyclic_pass (gr : Seed.Grown P bg I₀ J₀) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (m : H ∈ Seed.retained P ch J₀)
    (f : Physical.Edge A.n) :
    ∃ t : Pass bg h₀ H, Agrees P t ∧ subgraph t = J₀ ∧ Soft P t ∧
      (Quick P t f ∨ (¬Two (subgraph t) P.eventW (P.N^mu₁) ∧
        (Ring t.J (key f) → P.N^(-alpha0) ≤ P.G.w f))) := by
  have u := retained_le m
  have v := Specification.within u.1
  obtain ⟨cut,ok,sel⟩ := weak_cut P f (localize J₀ H)
  obtain ⟨y,hy⟩ := gr.connected.nonempty
  obtain ⟨i,M,a⟩ := prepare s gr m v (Seed.rootAt ⟨y,hy⟩ u.1) ok
  obtain ⟨p,q,b⟩ := a.compile u.2
  obtain ⟨t,h,_,e,g,_⟩ := b.route ok (s.toPrefixOK.chosen tune m) (gr.local_connected u.1)
  have k : removed t = cut.map (onEdges (localize J₀ H)) := by
    rw [removed_eq,e,b.mid,Option.map_map]
    exact congrArg (fun F => Option.map F cut) (funext onEdges_eq).symm
  refine ⟨t,h,by rw [subgraph,g];exact v,?_⟩
  rcases sel with ⟨l,w⟩|⟨rfl,w⟩
  · exact ⟨soft_cut s l (k.trans w),.inl (.inl ⟨l,k.trans w⟩)⟩
  have r : t.cut = none := Option.map_eq_none_iff.mp k
  refine ⟨none_soft r,?_⟩
  by_cases two : Two (subgraph t) P.eventW (P.N^mu₁)
  · exact .inl (.inr two)
  exact .inr ⟨two,by rw [g];exact w⟩


end
end NewtonI.Interval

