import CoulombR3.Section3.WindowCenterOrder
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

open Coordinates.Tree
attribute [local instance high] Replay.liveEq

theorem locked_result (a₁ : r.Assets B A b₀ k i H hn hc)
    (s₁ : r.SeedInfo B A b₀ k hn hc J cut) (ξ : J.verts) :
    ∃ q : Branch H, Result r B A k i hn hc (.specified J ξ cut) q ∧ Lengths q J ∧ LocalLock q.order J ∧
      (graphNullity J.coe = 0 → q.order.z ξ.val = ξ.val) := by
  obtain ⟨X,Y,P₀,j,js,pat,ac,ext,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s₁ ξ
  have log : PairedLog J (r.blk H hn hc i) ξ P₀ X Y cut (cost B A H hn hc)
      (PinMoment.clocks B A H hn hc) P.N (r.aCut P i) (r.bCut P i) (r.lo i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  have picked : ∃ c : Order H, Generated r B A k i hn hc c ∧
      c.π.omitted = (removals J X Y).toFinset ∧ c.π.middle = cut.map (embedEdge J) ∧
      (∀ x, z x ∈ J.verts → c.z x ∈ J.verts) ∧
      covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧ LocalLock c J ∧
      (graphNullity J.coe = 0 → c.z ξ.val = ξ.val) := by
    by_cases rank : graphNullity J.coe = 0
    · have empty : lift Subtype.val Y = ∅ := Finset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero ((internal_count a₁ s₁ pat (by omega)).trans rank.le))
      have nil : Y = [] := by
        by_contra h
        obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil Y h
        have t : embedEdge J e ∈ lift Subtype.val Y :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,m,rfl⟩)
        simp [empty] at t
      have mid : cut = none := by
        cases cut with
        | none => rfl
        | some e =>
          obtain ⟨_,t,_⟩ := ins
          rw [nil] at t
          contradiction
      obtain ⟨c,g,eq,m,root,_,x,y,lk⟩ := seed_order_center a₁ s₁ nil mid sub tree ori sz bound log
      refine ⟨c,g,eq,m,?_,x,y,lk,?_⟩
      · intro a h
        rw [root,shiftBase,ite_eq_left h]
        exact ξ.2
      intro _
      rw [root,shiftBase,ite_eq_left (stay _ _ (.refl _) ξ.2)]
    obtain ⟨c,g,eq,m,root,_,x,y,lk⟩ := seed_order_locked a₁ s₁ sub tree ori sz bound log
    exact ⟨c,g,eq,m,fun a h => root.symm ▸ h,x,y,lk,fun b => (rank b).elim⟩
  obtain ⟨c,g,eq,m,root,x,y,lk,fix⟩ := picked

  have l : c.forest = leftOver J X Y := forest_eq _ eq
  unfold leftOver removals at l
  rw [←l] at stay path
  refine ⟨⟨c,removals J X Y⟩,⟨g,m,nd,eq,restore,X,Y,rfl,x,y,res,?_,path,long,ask,?_⟩,?_,lk,fix⟩
  · change ∀ x y, c.forest.Reachable x y → y ∈ J.verts → c.z x ∈ J.verts
    exact fun x y h t => root _ (stay _ _ h t)
  · intro t rank
    obtain ⟨f,l,m,b,_⟩ := least t rank
    exact ⟨f.val,l,m,b⟩
  constructor <;> dsimp only
  · rw [x];exact external_count a₁ s₁ ξ ac ext
  · rw [y];exact internal_count a₁ s₁ pat
  · rw [x];exact fun e m => off e (List.mem_toFinset.mp m)
  · rw [y];exact core_inside pat s₁.pr

def ExactLocked (r : Coordinates.Range) (B : ExtendedBackground) (A ε D Z b₀ : ℝ)
    (k n : ℕ) :=
  ∀ {P : GroupSystem n} {H : Full n} {i : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)},
  Request r B A ε D Z b₀ k i hn hc (.specified J ξ cut) →
    ∃ q : Branch H, Result r B A k i hn hc (.specified J ξ cut) q ∧ Lengths q J ∧ LocalLock q.order J ∧
      (graphNullity J.coe = 0 → q.order.z ξ.val = ξ.val)

theorem locked_requests (ts : r.Tests b₀ k) (B : ExtendedBackground) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    ∀ᶠ n : ℕ in atTop, ∀ {U bM A d ε}, r.Window B U bM A d k n → ExactLocked r B A ε D Z b₀ k n := by
  filter_upwards [asset_proof ts B] with Z h
  intro D dp
  filter_upwards [h D dp] with n v
  intro U bM A d ε win P H i hn hc J ξ cut w
  obtain ⟨l⟩ := win.lane P w.phys i w.slot
  exact locked_result (v hn hc H i w.slot w.phys w.chosen w.clean l) w.permit ξ

end
end CoulombR3.Section3.Specification
