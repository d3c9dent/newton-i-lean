import NewtonI.Speed.Through

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}

def Meet (P : Trial A) (W : ℝ) (i j : Fin A.n) :=
  ∃ s ∈ P.P.J, ‖P.P.z s i - P.P.z s j‖ ≤ W

lemma Meet.all (m : Physical.Matches bg A A.n) (d : Drift P J W) (p : 0 ≤ W)
    (i : i₀ ∈ J.verts) (j : i₁ ∈ J.verts)
    (h : Meet P W i₀ i₁) (hs : s ∈ P.P.J) :
    ‖P.P.z s i₀ - P.P.z s i₁‖ ≤ amp bg * (10*W) := by
  obtain ⟨r,hr,y⟩ := h
  refine (shift m d d p i j (common hr hr) (common hs hs)).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (amp_one _)))
  linarith only [y]

def diamCost (bg : Background) := 4 + 20*amp bg + 2*routeCost bg (seedLimit bg)
lemma diam_pos (bg : Background) : 0 < diamCost bg := by
  unfold diamCost;linarith only [route_nn bg (seedLimit bg),amp_one bg]

lemma relative_velocity (P Q : Trial A) (i j : Fin A.n) (s : ℝ) :
    ‖(Restore.segment P i j s).2 - (Restore.segment Q i j s).2‖ ≤
      ‖P.P.z (max s 0) i - Q.P.z (max s 0) i‖ +
      ‖P.P.z (max s 0) j - Q.P.z (max s 0) j‖ := by
  unfold Restore.segment Restoration.castPin
  simp only [Prod.snd_sub]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (add_le_add (norm_snd_le (P.P.z (max s 0) i - Q.P.z (max s 0) i))
    (norm_snd_le (P.P.z (max s 0) j - Q.P.z (max s 0) j)))

lemma Linked.diameter (l : Linked P Q W tm b b' z₀)
    (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (fix : ∀ y, y ≠ v → b y = b' y) (ne : u ≠ v) (dp : height t u ≤ height t v)
    (p : Meet P W (code t u) (code t v)) (q : Meet Q W (code t u) (code t v)) :
    ‖(b v).2.2-(b' v).2.2‖ ≤ diamCost bg * W := by
  have h := VelocityTest.deeper_pos t.twigs dp ne
  let s := max (b v).1 0
  have hs : s ∈ P.commonSet Q := l.sync h
  have pay (y) (e : y ≠ v) (d : height t y ≤ height t v) :
      mismatch P Q t y s ≤ routeCost bg (seedLimit bg)*W := by
    have c := (VelocityTest.path_short t.twigs t.entry y).trans_le (Route.inside_size size)
    exact (l.through fix e d hs).trans (mul_le_mul_of_nonneg_right
      (route_mono bg (Nat.le_of_lt_succ c)) l.nn)
  have l₀ := p.all l.matchA l.driftP l.nn (code_mem ..) (code_mem ..) (P.common_left Q hs)
  have l₁ := q.all l.matchA l.driftQ l.nn (code_mem ..) (code_mem ..) (P.common_right Q hs)
  have near : mismatch P Q t v s ≤ amp bg*(10*W) + (routeCost bg (seedLimit bg)*W + amp bg*(10*W)) := by
    rw [norm_sub_rev] at l₀
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P.P.z s (code t u)) _).trans
      (add_le_add l₀ ((norm_sub_le_norm_sub_add_norm_sub _ (Q.P.z s (code t u)) _).trans
        (add_le_add (pay u ne dp) l₁)))
  let y := prev t v h
  have ds : height t y < height t v := Nat.lt_of_succ_le (treeParent_spec _ t.twigs t.entry v h).2.le
  have far := pay y (fun e => ds.ne (congrArg (height t) e)) ds.le
  have vel := (relative_velocity P Q (code t v) (code t y) (b v).1).trans (add_le_add near far)
  have ep := (norm_snd_le _).trans (l.viewP.pin _ h)
  have eq := (norm_snd_le _).trans (l.viewQ.pin _ h)
  rw [←l.times] at eq
  simp only [Prod.snd_sub] at ep eq
  rw [norm_sub_rev] at eq
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ep ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add vel eq))).trans_eq ?_)
  unfold diamCost
  ring


end
end NewtonI.Speed

