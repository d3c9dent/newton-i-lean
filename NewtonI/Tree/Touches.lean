import NewtonI.Tree.EdgeRate

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {P₀ : Trial A} {v₀ : PairId A.n → ℝ} {t₁ : H.verts → ℝ}
open Physical.Prefix

lemma tiny_pin (a : PrefixOK P ch C₀) (i : ℕ) (hi : i ≤ (Gcut bg)) (b : P.P.tiny e) :
    P.G.Q e ≤ P.N^(-(1/3:ℝ)+pinLevels bg (i+1)) := by
  have k := (pin_kappa_small bg h₀).1
  have d : d2 bg < pinLevels bg (i+1)/1000/200 :=
    (pin_chi_bounds bg (i:=i+1) (by omega)).1
  have kle : kappa bg err ≤ pinLevels bg (i+1) := by
    linarith only [d,k,pinLevels_pos bg (i+1)]
  have hb : A.b ≤ P.N^pinLevels bg (i+1) := by
    rw [P.scale,a.choice]
    exact Real.rpow_le_rpow_of_exponent_le P.one kle
  have hq := P.binary_Q b
  rw [show A.S = Pair.scale A.n from A.scale, Pair.scale, neg_div] at hq
  rw [Real.rpow_add P.nn]
  exact hq.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg P.nn.le _))

lemma tiny_inside (a : Ready P ch Mp C₀ p l u t₀)
    (b : P.P.tiny f) {i : Fin A.n} (hi : i ∈ H.verts) (hit : f.touch i) :
    Timing.key f ∈ H.edgeSet := by
  by_contra miss
  have lo := P.G.fuse_weight P.L (P.sizes a.stop) (P.binary_fuse b)
  have nu : P.L.nu = Physical.nu bg := by rw [Trial.L,a.choice];rfl
  have gap : 2*eps bg err < 1/3 - 5*P.L.nu := by rw [nu];exact ch.hEpsZeta.trans (zeta_nu bg)
  have hiw : P.G.w f ≤ P.N^(2*eps bg err) := by
    have g := Restore.border a (d:=2*eps bg err) le_rfl i hi
    have h : P.eventW (Timing.key f) ≤ P.N^(2*eps bg err) := by
      rcases hit with rfl | rfl
      · exact (P.event_pair f.ne).le.trans (g f.r f.ne miss)
      · rw [Timing.key,Sym2.eq_swap,P.event_pair f.ne.symm]
        exact g f.l f.ne.symm (by rw [Sym2.eq_swap];exact miss)
    simpa only [eventW,Trial.label,edge_key] using h
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one gap).not_ge (lo.trans hiw)

lemma tiny_adj (a : Ready P ch Mp C₀ p l u t₀) (b : P.P.tiny f)
    {i : Fin A.n} (hi : i ∈ H.verts) (hit : f.touch i) :
    ∃ x y : H.verts, p.M.Adj x y ∧ s(x.val,y.val) = Timing.key f := by
  have g : H.Adj f.l f.r := tiny_inside a b hi hit
  refine ⟨⟨f.l,g.fst_mem⟩,⟨f.r,g.snd_mem⟩,?_,rfl⟩
  rw [a.script.valid.2.2.1]
  refine ⟨fun e => f.ne (congrArg Subtype.val e),g,?_⟩
  change P.pinQ (Timing.key f) ≤ _
  rw [Trial.pinQ,Trial.label,edge_key]
  exact tiny_pin a.toPrefixOK p.i a.script.valid.1 b

lemma visible_incident (a : Ready P ch Mp C₀ p l u t₀) (b : Records P bg p w)
    (s : Records Q bg p w) (he : Timing.key e ∈ H.edgeSet)
    (h : f ∈ P.P.adjacentBinary e) : Q.P.tiny f ∧ A.key (P.seed f) = A.key (Q.seed f) := by
  obtain ⟨ea,eb⟩ := P.P.adjacent_iff.mp h
  have adj : H.Adj e.l e.r := he
  obtain ⟨x,y,xy,k⟩ := ea.2.elim
    (tiny_adj a eb adj.fst_mem) (tiny_adj a eb adj.snd_mem)
  have z : cellLabel P s(x.val,y.val) = cellLabel Q s(x.val,y.val) :=
    (b.2 s(x,y) xy).trans (s.2 s(x,y) xy).symm
  rw [k] at z
  simp only [cellLabel,Trial.label,edge_key,ite_eq_left eb] at z
  split at z
  · exact ⟨by assumption,Option.some.inj z⟩
  contradiction

end
end NewtonI.Tree

