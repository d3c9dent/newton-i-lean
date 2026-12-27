import NewtonI.Speed.Cost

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
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)

structure Row (bg : Background) (ρ h : ℝ) : Prop where
  pos : 0 ≤ ρ
  small : ρ ≤ 1/100
  high : h ≤ 1/10
  diff : lam bg / 500 ≤ h-ρ

lemma ordinary (bg : Background) :
    Row bg (testParams bg).rho ((testParams bg).sigma/2) := by
  have b := lam_small bg
  norm_num at b
  change Row bg (lam bg/100/100) (lam bg/100/2)
  constructor <;> linarith only [b,lam_pos bg]

lemma star (bg : Background) :
    Row bg (testParams bg).rhoStar (lamStar bg) := by
  have b := lam_small bg
  norm_num at b
  change Row bg (100*lam bg/100) (100*lam bg)
  constructor <;> linarith only [b,lam_pos bg]

lemma tau_nu (bg : Background) : seedTau bg ≤ nu bg := by
  unfold seedTau
  have l : seedB bg ≤ nu bg := pin_level_le bg _
  linarith only [l,nu_pos bg]

lemma eta_small (bg : Background) : seedEta bg ≤ 3/10 := by
  unfold seedEta
  linarith only [tau_nu bg,nu_cost bg]

lemma basic_gap (bg : Background) :
    Restore.bPlus bg * ((Gcut bg:ℝ)+1) ≤ negativeAllowance bg := by
  have b : Restore.bPlus bg ≤ alpha bg := by
    have w : Restore.bPlus bg = pinLevels bg 0 / 10^8 := by
      unfold Restore.bPlus pinB Pins.Powers.wide; rfl
    rw [w]
    linarith only [pinLevels_le_nuPin bg 0,nu_gap bg,alpha_pos bg]
  have p : 1 ≤ (Gcut bg:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have j := mul_le_mul_of_nonneg_right (le_self_pow₀ p (by decide : (3:ℕ) ≠ 0)) (alpha_pos bg).le
  unfold negativeAllowance
  linarith only [j,mul_le_mul_of_nonneg_right b (zero_le_one.trans p),
    mul_nonneg (zero_le_one.trans p) (alpha_pos bg).le]

lemma cost_gap (t : Pass bg h₀ H) (cut : t.cut = none) :
    12 * rate bg t.cut * insideCost t.q t.J ≤ 24 * negativeAllowance bg := by
  have c : (insideCost t.q t.J:ℝ) ≤ 2 * (Gcut bg:ℝ) := by
    exact_mod_cast (show insideCost t.q t.J ≤ 2 * Gcut bg from VelocityTest.inside_le t)
  rw [cut,show rate bg (none : Option (Sym2 t.J.verts)) = Restore.bPlus bg from rfl]
  linarith only [basic_gap bg,mul_le_mul_of_nonneg_left c (Restore.bPlus_pos bg).le,Restore.bPlus_pos bg]

lemma neg_le (bg : Background) : negativeAllowance bg ≤ nu bg := by
  have h := neg_gap bg
  rw [test_a] at h
  unfold nu
  linarith only [h,lam_pos bg]

lemma small_b (bg : Background) : Restore.bPlus bg ≤ nu bg := by
  linarith only [basic_gap bg,neg_le bg,mul_nonneg (Restore.bPlus_pos bg).le (Nat.cast_nonneg (α:=ℝ) (Gcut bg))]

def purchase (bg : Background) (M h : ℝ) := negativeAllowance bg - ((M-seedTau bg)+h)

lemma Row.gap (r : Row bg ρ h) : Restore.bPlus bg < h ∧ 0 < h := by
  have x := small_b bg
  unfold nu at x
  constructor <;> linarith only [x,r.diff,r.pos,lam_pos bg,Restore.bPlus_pos bg]

lemma Row.budget (r : Row bg ρ h) (t : Pass bg h₀ H) (cut : t.cut = none) (M : ℝ) :
    seedTau bg + (3*dg bg err/2 + margin bg M ρ) + purchase bg M h ≤ target t := by
  have e := eps_seed bg h₀
  unfold seedEta at e
  have d : 400*nu bg ≤ h-ρ := by unfold nu;linarith only [r.diff,lam_pos bg]
  unfold margin purchase target
  linarith only [cost_gap t cut,e,d,nu_pos bg,tau_nu bg,dg_small bg h₀,neg_le bg]

lemma Row.implies (r : Row bg ρ h) (p : 1/3 ≤ M+ρ) :
    3/10 ≤ M ∧ Restore.bPlus bg < M-seedTau bg := by
  constructor <;> linarith only [r.small,p,tau_nu bg,nu_cost bg,small_b bg]


end
end NewtonI.Speed

