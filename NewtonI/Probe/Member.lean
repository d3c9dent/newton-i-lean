import NewtonI.Probe.Sample
import NewtonI.Net.Fine
import NewtonI.Occupation.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000

open Net
open scoped Classical
set_option maxRecDepth 3900

/-- One constant can bound the cardinality, spatial range, travel and
occupation of every allowed group. Z is the physical number of particles. -/
def probeCap (K : ℕ) : ℝ := (K:ℝ)+1

lemma probeCap_pos (K : ℕ) : 0 < probeCap K := by unfold probeCap; positivity

structure PullFacts (B : NewtonBackground) (N K : ℕ) (R s : ℝ) {k : ℕ}
    (TG : Net.TestGroup k) (i : Fin k) : Prop where
  position : ∀ t ∈ TG.J, ‖TG.x i t‖ ≤ probeCap K
  flight : ∀ a ∈ TG.J, ∀ b ∈ TG.J, a ≤ b →
    ‖TG.x i b - TG.x i a‖ ≤ probeCap K * ((b-a) + (N:ℝ)⁻¹)
  variation : (∫ t in (0:ℝ)..s, ‖TG.uDeriv i t‖) ≤ probeH N / Real.sqrt R
  duration : ∀ z : PhasePoint, ∀ Q p : ℝ, 2 * Real.sqrt R < Q → R / (2 * Q) ≤ p →
    volume (Icc 0 s ∩
        {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => (B.Φ u z).2) t ∧
          probeB R (TG.v i) (fun u => (B.Φ u z).2) t ≤ Q} ∩
        {t : ℝ | probeR (TG.x i) (fun u => (B.Φ u z).1) t ≤ p}) ≤
      ENNReal.ofReal (probeCap K * p / Q)

def IsPullMember (B : NewtonBackground) (N K : ℕ) (R s : ℝ) {k : ℕ}
    (TG : Net.TestGroup k) (i : Fin k) : Prop :=
  k ≤ K ∧ TG.Z = (N:ℝ) ∧ TG.t₁ = s ∧ PullFacts B N K R s TG i ∧
    (∀ j, ∀ t ∈ TG.J, ‖TG.g j t‖ ≤ R * (Real.log (N : ℝ)) ^ 2)

lemma PullFacts.restrict {B : NewtonBackground} {N K : ℕ} {R s : ℝ} {k : ℕ}
    {TG : Net.TestGroup k} {i : Fin k} (h : PullFacts B N K R s TG i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ s) (z : PhasePoint)
    {Q p : ℝ} (hQ : 2 * Real.sqrt R < Q) (hp : R/(2*Q) ≤ p) :
    volume (Icc a b ∩
        {t : ℝ | Q / 2 < probeB R (TG.v i) (fun u => (B.Φ u z).2) t ∧
          probeB R (TG.v i) (fun u => (B.Φ u z).2) t ≤ Q} ∩
        {t : ℝ | probeR (TG.x i) (fun u => (B.Φ u z).1) t ≤ p}) ≤
      ENNReal.ofReal (probeCap K * p / Q) :=
  by
    apply le_trans _ (h.duration z Q p hQ hp)
    apply measure_mono
    exact fun _ ht => ⟨⟨Icc_subset_Icc ha hb ht.1.1,ht.1.2⟩,ht.2⟩

end
end NewtonI
