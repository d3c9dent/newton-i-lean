import NewtonI.Tree.TinyMass
import NewtonI.Descent.Grid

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
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}
open NewtonI.Descent
variable {q₀ p₀ δ N m M : ℝ}

def depthRadius (N q δ : ℝ) := Descent.distance N⁻¹ q (N^δ)

def depthBox (T N q δ M : ℝ) : Set RoughPin :=
  Icc (0:ℝ) T ×ˢ (Descent.window N⁻¹ (depthRadius N q δ) q M ∩
    {z | ‖z.1‖ ≤ 8 * depthRadius N q δ})

lemma depthBox_meas (T N q δ M : ℝ) : MeasurableSet (depthBox T N q δ M) :=
  measurableSet_Icc.prod ((Descent.window_meas ..).inter
    (measurableSet_le measurable_fst.norm measurable_const))

def depthPrice (bg : Background) (N q δ : ℝ) : Price where
  raw := (depthBox bg.T N q δ (2*bg.M)).indicator
    (fun _ => ENNReal.ofReal (N * freq bg N⁻¹ (depthRadius N q δ)))
  bill := (depthBox bg.T N q δ (2*bg.M)).indicator
    (fun _ => ENNReal.ofReal (N * freq bg N⁻¹ (depthRadius N q δ)))
  source := measurable_const.indicator (depthBox_meas ..)
  target := measurable_const.indicator (depthBox_meas ..)
  fin j := by simp only [indicator]; split <;> finiteness

lemma sharp_range {Q r θ : ℝ} (hm : 0 < m) (hr : 0 < r) (hu : 0 < Q)
    (hd : 0 < d) (eq : θ = m*r⁻¹/Q^2)
    (lo : q₀/2 ≤ Q) (hi : Q ≤ q₀) (hh : θ = d) :
    Descent.distance m q₀ d ≤ r ∧ r ≤ 4*Descent.distance m q₀ d := by
  have hq := hu.trans_le hi
  refine ⟨(class_range hm hr hu hd eq lo hi (by linarith) hh.le).1,?_⟩
  have bottom := (le_div_iff₀ (by positivity : 0 < Q^2)).mp (hh.ge.trans_eq eq)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2) hd.le
  have y : q₀^2*d ≤ 4*(m*r⁻¹) := by linarith only [bottom,b]
  unfold Descent.distance
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← div_eq_mul_inv,←mul_div_assoc,le_div_iff₀ hr] at y
  linarith only [y]

lemma replacement_lower (s : P.Stopped) (hd : P.deep e) (hm : Matches bg A A.n)
    (hp : 0 < p₀) (hl : p₀ ≤ P.G.p e) :
    P.newtimeDensity s hd ≤ freq bg P.N⁻¹ p₀ := by
  have h := P.nn
  have c : (P.arc s hd.1).C = arcConst bg := by
    rw [P.arc_C,hm.2.2.1,hm.2.2.2.1,arcConst]
  have f : P.newtimeScale e ≤ fall P.N⁻¹ p₀ := by
    rw [← fall_newtime]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (inv_anti₀ hp hl) (by positivity))
  have cc := arcConst_pos bg
  have hh := P.G.pp e
  calc
    _ = 2*arcConst bg * P.newtimeScale e / P.G.p e := by
      rw [newtimeDensity,newtimeC,c]
      field_simp
    _ ≤ _ := div_le_div₀ (by unfold fall; positivity)
      (mul_le_mul_of_nonneg_left f (by positivity)) hp hl

lemma window_neg {V : PhasePoint} (a : V ∈ Descent.window m p₀ q₀ M) :
    -V ∈ Descent.window m p₀ q₀ M := by
  simpa [Descent.window,Descent.shell] using a

lemma oriented_window (o : Orientation q) (ht : 0 ≤ v i)
    (g : P.P.z (v i) (physicalEdge P q i).l - P.P.z (v i) (physicalEdge P q i).r ∈
      Descent.window m p₀ q₀ M) :
    actual o v P i ∈ Descent.window m p₀ q₀ M := by
  have id : actual o v P i =
      P.P.z (v i) (o.child i) - P.P.z (v i) (o.father i) := by
    simp [actual,Restore.segment,castPin,min_eq_right ht,max_eq_left ht]
    rfl
  rw [id]
  rw [physical_eq P o] at g
  rcases Edge.orientation (o.ne i) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at g
    exact g
  rw [a,b] at g
  simpa only [neg_sub] using window_neg g

end
end NewtonI.Tree



