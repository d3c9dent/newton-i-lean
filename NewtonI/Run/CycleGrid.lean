import NewtonI.Duo.Paper
import NewtonI.Interval.Paper
import NewtonI.Retry.Paper
import NewtonI.Run.Singles

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Run
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)




open NewtonI.Seed (Numbers)
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)}

abbrev Grid (bg : Physical.Background) :=
  Option (Fin (Gcut bg + 1) × Fin (Pins.Powers.count (Gcut bg)))

def test (bg : Physical.Background) : Grid bg → ℕ × ℝ × ℝ
  | none => (kCyc bg,aCyc bg,bCyc bg)
  | some (i,j) => (Sync.size (Gcut bg) (pinB bg i j),pinA bg i j,pinB bg i j)

lemma legal (bg : Physical.Background) (j : Grid bg) :
    Numbers bg (test bg j).1 (test bg j).2.1 (test bg j).2.2 := by
  rcases j with _|⟨i,j⟩
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨i,Nat.le_of_lt_succ i.isLt,j,j.isLt,rfl,rfl,rfl⟩

def cycles (X : Sample A.n → Trial A) (bg : Physical.Background) :=
  {x | ∃ k a b, Numbers bg k a b ∧ Stop.CycleHit (X x) k a b}

lemma cycle_union {μ : Measure (Sample A.n)} {L : ℝ}
    (h : ∀ k a b, Numbers bg k a b → μ (E ∩ {x | Stop.CycleHit (X x) k a b}) ≤
      ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg))) :
    μ (E ∩ cycles X bg) ≤
      ENNReal.ofReal ((Fintype.card (Grid bg)*L)*(n:ℝ)^(-7*seedTau bg)) := by
  let V (i : Grid bg) := E ∩ {x | Stop.CycleHit (X x) (test bg i).1 (test bg i).2.1 (test bg i).2.2}
  have m : E ∩ cycles X bg ⊆ ⋃ j ∈ Finset.univ, V j := by
    rintro y ⟨hy,k,a,b,u,z⟩
    rcases u with ⟨rfl,rfl,rfl⟩|⟨i,p,j,q,rfl,rfl,rfl⟩
    · exact mem_iUnion₂.mpr ⟨none,Finset.mem_univ _,hy,z⟩
    exact mem_iUnion₂.mpr ⟨some (⟨i,Nat.lt_succ_of_le p⟩,⟨j,q⟩),Finset.mem_univ _,hy,z⟩
  refine (measure_mono m).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => h _ _ _ (legal bg i))).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma classify (v : Plain.Venue X E ch Mp C₀ C a) :
    E ∩ {x | Other (X x) bg} ⊆
      (E ∩ Speed.velocityTests X) ∪ (E ∩ Retry.repeated X) ∪
      (E ∩ NewtonI.Interval.interval X bg) ∪ (E ∩ cycles X bg) := by
  rintro y ⟨hy,u⟩
  rcases NewtonI.Seed.other u with ⟨e,f,h,r|⟨i,p,w⟩⟩|z
  · rcases Speed.local_split.mp r with t|t|t|t
    · exact .inl (.inl (.inl ⟨hy,e,f,h,.inl t⟩))
    · exact .inl (.inl (.inl ⟨hy,e,f,h,.inr t⟩))
    · exact .inl (.inl (.inr ⟨hy,e,f,h,t⟩))
    have q : (X y).L = testParams bg := by rw [Trial.L,(v.prior y hy).choice];rfl
    exact .inl (.inr ⟨hy,_,.inl q,e,t⟩)
  · exact .inl (.inr ⟨hy,_,.inr ⟨i,p,rfl⟩,e,w⟩)
  exact .inr ⟨hy,z⟩


end
end NewtonI.Run
