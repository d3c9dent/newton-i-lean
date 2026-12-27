import CoulombR3.Section3.SeedMembers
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

theorem exact_result (a₁ : r.Assets B A b₀ k i H hn hc)
    (s₁ : r.SeedInfo B A b₀ k hn hc J cut) (ξ : J.verts) :
    ∃ q : Branch H, Result r B A k i hn hc (.specified J ξ cut) q ∧ Lengths q J := by
  obtain ⟨X,Y,P₀,j,js,pat,ac,ext,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s₁ ξ
  have log : PairedLog J (r.blk H hn hc i) ξ P₀ X Y cut (cost B A H hn hc)
      (PinMoment.clocks B A H hn hc) P.N (r.aCut P i) (r.bCut P i) (r.lo i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  obtain ⟨c,g,eq,m,root,pj,x,y⟩ := seed_order a₁ s₁ sub tree ori sz bound log

  have l : c.forest = leftOver J X Y := forest_eq _ eq
  unfold leftOver removals at l
  rw [←l] at stay path
  refine ⟨⟨c,removals J X Y⟩,⟨g,m,nd,eq,restore,X,Y,rfl,x,y,res,?_,path,long,ask,?_⟩,?_⟩
  · change ∀ x y, c.forest.Reachable x y → y ∈ J.verts → c.z x ∈ J.verts
    rw [root]; exact stay
  · intro t rank
    obtain ⟨f,l,m,b,_⟩ := least t rank
    exact ⟨f.val,l,m,b⟩
  constructor <;> dsimp only
  · rw [x];exact external_count a₁ s₁ ξ ac ext
  · rw [y];exact internal_count a₁ s₁ pat
  · rw [x];exact fun e m => off e (List.mem_toFinset.mp m)
  · rw [y];exact core_inside pat s₁.pr

def Exact (r : Coordinates.Range) (B : ExtendedBackground) (A ε D Z b₀ : ℝ)
    (k n : ℕ) :=
  ∀ {P : GroupSystem n} {H : Full n} {i : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)},
  Request r B A ε D Z b₀ k i hn hc (.specified J ξ cut) →
    ∃ q : Branch H, Result r B A k i hn hc (.specified J ξ cut) q ∧ Lengths q J

theorem exact_requests (ts : r.Tests b₀ k) (B : ExtendedBackground) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    ∀ᶠ n : ℕ in atTop, ∀ {U bM A d ε}, r.Window B U bM A d k n → Exact r B A ε D Z b₀ k n := by
  filter_upwards [asset_proof ts B] with Z h
  intro D dp
  filter_upwards [h D dp] with n v
  intro U bM A d ε win P H i hn hc J ξ cut w
  obtain ⟨l⟩ := win.lane P w.phys i w.slot
  exact exact_result (v hn hc H i w.slot w.phys w.chosen w.clean l) w.permit ξ

end
end CoulombR3.Section3.Specification
