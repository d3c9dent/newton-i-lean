import NewtonI.Joined.Witness

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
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

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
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
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.TwoChords.Paper (Choices Channels ticks Slots marginal projection deposit excess deposit_ne two_prod)
open NewtonI.Spread (timeCharge timeCharge_m conditional Short)
variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : Physical.Edge A.n}
  {T : Set (Pins.Times A.n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}


open NewtonI.Anchor (Frame)
open NewtonI.Spread (Layout)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (Extra ends raised sub_raised clocks clocks_m)
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S₂ : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}

open NewtonI.Timing
open NewtonI.Seed (Pass Guard subgraph Picture Badge Bid Timer)
open NewtonI.Anchor (Mount wallet mu₀ iota)
open NewtonI.Spread (Exposure edge_time Support_of_hit)
open NewtonI.Tree (PriceData priceData)
open scoped Sym2
variable {p₂ : I → RoughPin} {Y₂ : a.J.verts → ℝ → PhasePoint}
  {G₁ : SimpleGraph a.J.verts} {S₁ : Finset a.J.verts} {h : Mount a}
  {s₂ : Slots G₁ (I ⊕ Fin 2)} {F : PriceData}
  {L₁ : Level A.n (zoom F) μ C} {apex : Option (Physical.Edge A.n)}
  {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {a' b' : ℝ} [Short B]

variable (env : Setting a P ch C₀ F B μ C apex)
    (chan : Channels a w₂)

open NewtonI.Tree (capD)
open NewtonI.Seed (fees tags)
open CoulombR3.Section3.TwoChords.Paper (excess_le excess_mul)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₃ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {P' : Trial A} {C₁ : ℝ}
  {j₁ : Core t₁.q t₁.J} {h₁ : Mount t₁} {y₁ : Input h₁.slot} {mode fixed : Bool}
  (pic : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ tm z₃)

open NewtonI.Coordinates
open NewtonI.Seed (rate_band pair_tagged)
variable {w₃ : Choices t₁} (cx : Channels t₁ w₃)
    (env₁ : Setting t₁ P ch C₀ F B μ C apex)

variable (wt : h₁.Witness B fixed L P mode (focus t₁.J z₃).1 y₁)
    (att : h₁.Attached e) (only : Anchor.Only P (subgraph t₁) e)

open NewtonI.Anchor (follow follow_cont follow_at follow_eq)
open NewtonI.TwoChords.Residence (Moves)
open scoped _root_.Interval
variable {X Y₄ : ℝ → PhasePoint}
lemma moves_cast (c : ContinuousOn X B.interval)
    (pos : ∀ t ∈ Icc 0 B.T, X t = Y₄ t)
    (der : ∀ t ∈ Icc 0 B.T, HasDerivAt (fun u => (Y₄ u).1) (Y₄ t).2 t)
    (neg : ∀ t ≤ 0, X t = Restoration.castPin t (Y₄ 0)) :
    Moves B X := by
  refine ⟨c,?_⟩
  intro t ht
  have a : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.zero.2⟩
  rw [pos 0 a]
  rcases le_total 0 t with h|h
  · have m : uIcc 0 t ⊆ Icc 0 B.T := uIcc_subset_Icc a ⟨h,ht.2⟩
    rw [pos t ⟨h,ht.2⟩]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun r => (Y₄ r).1)
      (fun u hu => by rw [pos u (m hu)];exact der u (m hu))
      (c.snd.mono (uIcc_subset_Icc B.zero ht)).intervalIntegrable).symm
  have v : (∫ s in (0:ℝ)..t, (X s).2) = ∫ _s in (0:ℝ)..t, (Y₄ 0).2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    have b := (show u ≤ 0 by rw [uIcc_of_ge h] at hu; exact hu.2)
    dsimp only
    rw [neg u b]
    rfl
  rw [v,neg t h,intervalIntegral.integral_const,sub_zero]
  simp [Restoration.castPin,min_eq_left h]

lemma coupled (eq : A.T = B.T) (pn : 0 < N) (pr : 0 < R) (s : ℝ) (z : Anchor.Pair) :
    Moves B (fun t => (follow A.D.B N R s z t).1) ∧
      Moves B (fun t => (follow A.D.B N R s z t).2) := by
  have c : Continuous (follow A.D.B N R s z) :=
    (follow_cont A.D.B N R).comp (f:=fun t : ℝ => ((s,z),t))
      (continuous_const.prodMk continuous_id)
  have g t (ht : t ≤ 0) :
      follow A.D.B N R s z t = (Restoration.castPin t (Anchor.run A.D.B N R s z 0).1,
        Restoration.castPin t (Anchor.run A.D.B N R s z 0).2) := by
    rw [follow_at (ht.trans A.D.B.hT.le)]
    simp only [pin,max_eq_right ht ]
  exact ⟨moves_cast (Y₄:=fun t => (Anchor.run A.D.B N R s z t).1) c.fst.continuousOn
      (fun t ht => congrArg Prod.fst (follow_eq (show t ∈ Icc 0 A.D.B.T from ⟨ht.1,ht.2.trans_eq eq.symm⟩) _ _ _ _))
      (fun t ht => (Anchor.run_deriv (B:=A.D.B) pn pr s z ⟨ht.1,ht.2.trans_eq eq.symm⟩).x₁)
      (fun t ht => congrArg Prod.fst (g t ht)),
    moves_cast (Y₄:=fun t => (Anchor.run A.D.B N R s z t).2) c.snd.continuousOn
      (fun t ht => congrArg Prod.snd (follow_eq (show t ∈ Icc 0 A.D.B.T from ⟨ht.1,ht.2.trans_eq eq.symm⟩) _ _ _ _))
      (fun t ht => (Anchor.run_deriv (B:=A.D.B) pn pr s z ⟨ht.1,ht.2.trans_eq eq.symm⟩).x₂)
      (fun t ht => congrArg Prod.snd (g t ht))⟩

include wt env₁ in
lemma high_motion : Allowed t₁ B P μ (h₁.compare B fixed L mode y₁) := by
  intro i
  refine ⟨?_,fun t ht => (wt.close h₁ i t ht).trans (env₁.field.room.tight_anchor _)⟩
  let x := Anchor.followAt A (Anchor.cutDepth A bg err) fixed (h₁.launch mode y₁) y₁.2.1
  have pr : 0 < Anchor.radius P.N (Anchor.cutDepth A bg err) fixed := by
    have hh : 0 < (A.n:ℝ) := P.nn
    unfold Anchor.radius Anchor.cutDepth
    split <;> positivity [P.nn]
  have z := coupled env₁.stop P.nn pr (h₁.launch mode y₁) y₁.2.1
  change Moves B (fun t => h₁.walk B L x (h₁.bundle y₁) i t)
  by_cases u : i = h₁.left
  · subst i
    simp only [Frame.walk_left]
    exact z.1
  by_cases v : i = h₁.right
  · subst i
    simp only [Frame.walk_right]
    exact z.2
  simp only [Frame.walk_free _ (show h₁.free i from ⟨u,v⟩)]
  exact Residence.free _ _ _


end
end NewtonI.TwoChords.Paper

