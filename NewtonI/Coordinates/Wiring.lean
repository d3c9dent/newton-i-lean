import NewtonI.Coordinates.Blocks
import NewtonI.Coordinates.Playback
import NewtonI.Coordinates.Rails
import NewtonI.Coordinates.Selected
import CoulombR3.Section3.CoordinatesList

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
open Replay
open CoulombR3.Section3.Coordinates.Tree
attribute [local instance high] Replay.liveEq
variable {l : List (Move H.verts)} {i j : ℕ} {t₀ : H.verts → ℝ}

abbrev reinstated (p : PinLedger.Plan H) := edges p.M ∪ p.L.toFinset
abbrev remaining (p : PinLedger.Plan H) := edges p.U \ edges p.M

lemma step_budget (h : p.Valid bg P) : p.L.length ≤ (stages bg) := by
  have m := h.2.2.2.2.2.1
  unfold stages Pins.Powers.count
  omega

lemma support (h : p.Valid bg P) :
    p.L.toFinset ⊆ edges H.coe ∧ Disjoint (edges p.M) p.L.toFinset ∧
      (p.L.toFinset.card:ℝ) ≤ (limit bg) := by
  obtain ⟨_,_,_,_,nd,len,_,_,_,_,_,_,hd,_⟩ := h
  refine ⟨fun e he => edges_iff.mpr (hd e (List.mem_toFinset.mp he)).1,
    Finset.disjoint_left.mpr (fun _ m n => (hd _ (List.mem_toFinset.mp n)).2 (edges_iff.mp m)),?_⟩
  unfold limit
  rw [List.toFinset_card_of_nodup nd]
  exact Nat.cast_le.mpr len.le

lemma split (h : p.Valid bg P) :
    Disjoint (reinstated p) (remaining p) ∧ reinstated p ∪ remaining p = edges H.coe := by
  have m := (support h).1
  have t : edges p.U = edges H.coe \ p.L.toFinset := by
    ext e
    rw [edges_iff,Finset.mem_sdiff,edges_iff,PinLedger.Plan.U,edgeSet_deleteEdges,List.mem_toFinset]
    rfl
  have b : edges p.M ⊆ edges p.U :=
    fun _ he => edges_iff.mpr (edgeSet_mono h.2.2.2.2.2.2.1 (edges_iff.mp he))
  unfold reinstated remaining
  rw [t] at b ⊢
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro e x y
    simp only [Finset.mem_union,Finset.mem_sdiff] at x y
    tauto
  ext e
  have l := @b e
  have r := @m e
  simp only [Finset.mem_union,Finset.mem_sdiff] at l r ⊢
  tauto

lemma linked (w : Weld p L u) : Linked L p u (remaining p) := by
  have m (e) (h : e ∈ remaining p) : e ∈ p.U.edgeSet ∧ e ∉ p.M.edgeSet := by
    simpa only [remaining,Finset.mem_sdiff,edges_iff] using h
  exact ⟨fun e h => edges_iff.mpr (edgeSet_mono (deleteEdges_le _) (m e h).1),
    fun e h => (m _ h).1,fun e h => (m _ h).2,fun i j h => w _ _ (m _ h).1 (m _ h).2⟩

lemma Playback.fit (s : Playback P bg p l) (T : Twin P Q)
    (times : ∀ e ∈ H.edgeSet, u e ≤ P.commonTime Q)
    (init : ∀ v, p.z v = v → t₀ v ≤ P.commonTime Q) :
    (gaugeAt p l u t₀).Fits (P.commonTime Q) := by
  refine s.basis.fits T.ha ?_ (fun _ _ h => times _ (deleteEdges_le _ h))
  intro v hv
  unfold roots setRoot
  cases eq : lock (blank p) p.M l v with
  | none => exact init v hv
  | some j =>
    obtain ⟨x,y,rfl,z⟩ := s.manual.edge eq
    have b : Basis (blank p) p.U p.M p.z (fun _ => 0) (fun _ => 0) := by
      obtain ⟨_,_,_,mt,_,_,sub,ac,_,ass,_⟩ := s.valid
      exact Tree.basis ac ass sub mt _ _
    have adj : H.Adj x y := deleteEdges_le _ (b.adj z)
    exact max_le (times s(x.val,y.val) adj) T.ha

def Cells (P Q : Trial A) (p : PinLedger.Plan H) :=
  ∀ i j : H.verts, p.M.Adj i j →
    (P.nonTiny s(i.val,j.val) ∧ Q.nonTiny s(i.val,j.val)) ∨ P.SameCell Q (P.label s(i.val,j.val))

lemma grid {C₁ C₂ : ℝ} (a : Playback P bg p l) (b : Playback Q bg p l) (T : Twin P Q)
    (fit : (gaugeAt p l u t₀).Fits (P.commonTime Q)) (len : P.commonTime Q ≤ A.T)
    (tr : Pins.Tracks H A.T u C₁) (price : (C₁+2)*A.T ≤ C₂)
    (prop : Propagation H (P.commonTime Q) C₂ P.N ε (pinLevels bg (p.i+1)) T.kE
      (P.markedPassage Q (pinLevels bg (p.i+1))))
    (binary : BinaryTransfer P Q H (pinLevels bg (p.i+1)) (P.N^(6*ε+3*pinLevels bg (p.i+1))))
    (hs : 2 ≤ P.N^ε) (he : 0 ≤ ε) (cells : Cells P Q p) :
    Grid T H (gaugeAt p l u t₀) p.M (Tree.ht p.U p.z) u C₁ A.T (2*ε) (pinLevels bg (p.i+1)) := by
  have y := a.basis (u:=u) (t₀:=t₀)
  refine ⟨y.rooted,fit,len,tr,fun _ _ h => deleteEdges_le _ (y.adj h),?_,
    NewtonI.Coordinates.enlarge (P:=P) (Q:=Q) prop price he,?_⟩
  · intro i j h n
    rw [Layout.anchor,y.other h n]; rfl
  intro i j m
  have v := m
  rw [a.valid.2.2.1] at v
  have z := m
  rw [b.valid.2.2.1] at z
  have adj : H.Adj i j := v.2.1
  exact physical_pair T y.mt prop binary hs he m adj
    ⟨by simpa using adj.ne,v.2.2,z.2.2⟩ (cells i j m)

end
end NewtonI.Coordinates



