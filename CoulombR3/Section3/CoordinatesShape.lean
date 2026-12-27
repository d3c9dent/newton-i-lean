import CoulombR3.Section3.CoordinatesGauge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g h : ℝ} {z : ℕ} {W : CoordPowers z}


open CoulombR3.Section3.Coordinates.Tree
variable {r : H.verts → ℝ} {root : H.verts → H.verts} {C ε : ℝ}
variable (u : Basis L F R root t r) (inc : F ≤ H.coe)
    (lp : R = Pins.pairs H (labels T.size T.l.one) v)
    (rp : R = Pins.pairs H (labels T.size T.r.one) v)

lemma pair_low {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    (q : R = Pins.pairs H (labels hn hc) v) (h : e ∈ R.edgeSet) :
    (edge H hn hc e).initialScale ≤ P.N^(-(1/3:ℝ)+v) := by
  induction e using Sym2.inductionOn with
  | _ x y => rw [q] at h; exact ((Pins.pairs_iff ..).mp h).2

lemma pair_high {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    (q : R = Pins.pairs H (labels hn hc) v) (mem : e ∈ H.coe.edgeSet) (h : e ∉ R.edgeSet) :
    P.N^(-(1/3:ℝ)+v) < (edge H hn hc e).initialScale := by
  rw [q,Pins.pairs,edgeSet_deleteEdges] at h
  exact not_not.mp (fun x => h ⟨mem,x⟩)

include u lp in
theorem wiring :
    Wires T v H F R L t :=
  ⟨u.ac,fun _ h => pair_low lp h,fun e g => Tree.Basis.listed e u g⟩

include u lp rp inc

theorem structure_forest
    (visible : ∀ e ∈ F.edgeSet, -1 ≤ t (embedEdge H e))
    (matchSet : ∀ e ∈ F.edgeSet, e ∉ R.edgeSet →
      (matched B U p (edge H T.size T.l.one e) ↔ matched B U p (edge H T.size T.r.one e))) :
    Nonpair T B U p v H L t (edges F \ edges R) := by
  have sub (e) (he : e ∈ edges F \ edges R) :
      e ∈ F.edgeSet ∧ e ∉ R.edgeSet ∧ e ∈ H.coe.edgeSet := by
    rw [Finset.mem_sdiff,edges_iff,edges_iff] at he
    exact ⟨he.1,he.2,edgeSet_mono inc he.1⟩
  exact ⟨fun _ m => edges_iff.mpr (sub _ m).2.2,
    fun _ m => visible _ (sub _ m).1,fun _ m =>
      (wiring (T:=T) u lp).listed _ (sub _ m).1 (sub _ m).2.1,
    fun _ m => pair_high lp (sub _ m).2.2 (sub _ m).2.1,
    fun _ m => pair_high rp (sub _ m).2.2 (sub _ m).2.1,
    fun _ m => matchSet _ (sub _ m).1 (sub _ m).2.1⟩

theorem structure_grid
    (scale : duration P Q ≤ B.T)
    (times : ∀ e ∈ H.edgeSet, t e ≤ duration P Q)
    (choose : ∀ j, root j = j → r j ≤ duration P Q)
    (a : Pins.Tracks H B.T t C)
    (m : Propagation H (duration P Q) ((C+2)*B.T) n ε v T.kE
      (Diagonal.eligible (labels T.size T.l.one) (labels T.size T.r.one) v)) :
    Grid T H L R (ht F root) t C B.T ε v := by
  refine ⟨u.rooted,u.fits T.ha choose (fun _ _ h => times _ (inc h)),scale,a,
    fun _ _ h => inc (u.adj h),fun i j h n => ?_,fun i j h => ?_,m⟩
  · rw [Layout.anchor,u.other h n]; rfl
  have l := pair_low (e:=s(i,j)) lp h
  have q := pair_low (e:=s(i,j)) rp h
  rw [T.l.size] at l
  rw [T.r.size] at q
  exact ⟨l,q⟩

end
end CoulombR3.Section3.Coordinates
