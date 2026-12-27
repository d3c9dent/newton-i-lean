import NewtonI.Singles.Heavy

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {u : Levels A.n}

lemma keep_depth (a : Script P bg p l) (b : PrefixOK P ch C₀)
    (m : Matches bg A A.n) (y : Tuned bg ch Mp C₀ A.n)
    {w : Sym2 H.verts} {r : ℝ} (v : DepthBand P (edgeOf P H w) r δ) : w ∉ p.L := by
  intro out
  have t := heavy_depth m y b v
  have big : P.N^zeta bg < (pinRates P bg p).mass w :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (by linarith [zeta_nu bg,nu_pos bg])) t
  have g := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  have small (j : ℕ) (hj : j < l.length) :
      (pinRates P bg p).lo j ≤ P.N^zeta bg ∧ (pinRates P bg p).hi j ≤ P.N^zeta bg := by
    have k := PinLedger.slot_count ((hj.trans_le a.short).trans a.valid.2.2.2.2.2.1)
    obtain ⟨lo,_,_,_,hi,_⟩ := (pinLimits bg).tests p.i a.valid.1 j k
    change P.N ^ (-pinA bg p.i j) ≤ P.N^zeta bg ∧ P.N ^ pinB bg p.i j ≤ P.N^zeta bg
    unfold zeta
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg]),
      Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg])⟩
  have h : w ∈ covered l := by rw [a.covered,List.mem_toFinset]; exact out
  obtain ⟨_,_,r,_⟩ := group_of_high g h big small
  obtain ⟨w',hf,adj⟩ := r.beside
  have s := (P.proposition_local b.stop).neighbors _ (P.angular v.deep) _ adj
  have d : P.L.lamStar = lamStar bg := by rw [Trial.L,b.choice];rfl
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    (show P.L.lamStar < (1:ℝ)/3 by rw [d]; exact (lamStar_small bg).trans (by norm_num))).not_ge
      (t.trans ((r.least _ hf).trans s))

lemma Hit.exists_index (v : Hit P ch e u) (s : PrefixOK P ch C₀) (m : Matches bg A A.n)
    (y : Tuned bg ch Mp C₀ A.n) (a : Script P bg p l) (f : Frame p q)
    (he : key e ∈ H.edgeSet) :
    ∃ i : Ed q, i.val ∈ q.order.forest.edgeSet ∧ TreeVolume.label q i = key e := by
  rw [← H.image_coe_edgeSet_coe] at he
  obtain ⟨w,hw,eq⟩ := he
  have h : w ∉ p.L := by
    cases u with
    | none =>
      apply keep_mark a s
      change embedEdge H w = _ at eq
      rw [eq]
      exact (P.marked_iff (ranks bg err h₀) (Tree.nu_eq s).symm).mpr (P.binary_fuse v.1)
    | some j =>
      have h : edgeOf P H w = e := by
        change embedEdge H w = _ at eq
        rw [edgeOf,eq];simp only [Trial.label,edge_key]
      exact keep_depth a s m y (r:=dyad j) (δ:=df bg err) (by rw [h];exact v)
  have d : w ∈ q.order.forest.edgeSet := by
    rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
    exact ⟨hw,h⟩
  exact ⟨⟨w,edgeSet_mono f.below d⟩,d,eq⟩

end
end NewtonI.Singles

