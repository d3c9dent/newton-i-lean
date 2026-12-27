import NewtonI.Seed.Invoice

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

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

abbrev RoutesOf (bg : Background) {err : ℝ} (h : 0 < err) (n : ℕ) :=
  Specification.Routes (scaleRange bg h) n
abbrev Menu (A : Cover.Family) (bg : Background) {err : ℝ} (h : 0 < err) (k : ℕ) :=
  ∀ H : Full A.n, ∀ t : Pass bg h H, Fin k → Bid A t.q
abbrev Owners (n : ℕ) (bg : Background) {err : ℝ} (h : 0 < err) (k : ℕ) (ι : Type) :=
  ∀ H : Full n, Pass bg h H → Fin k → Option ι

variable {ι : Type} [Fintype ι] {m₀ : Menu A bg h₀ k} {owner : Owners A.n bg h₀ k ι}
  {b : ℝ≥0∞} {o₁ : ι} {j₁ : Fin k} {pr : (X y).Prescribed Mp}

def SuitableOn (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (C₀ C a : ℝ) (M : Menu A bg h₀ k) :=
  ∀ H t j d, PricedOn X ch Mp C₀ C a t d (M H t j)

def Suitable (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ) (M : Menu A bg h₀ k) :=
  ∀ H t j d, Priced ch Mp C₀ C a t d (M H t j)

variable (b₀ : Stop.Known X (qChoice bg err h₀) σ)

def line (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (M : Menu A bg h₀ k) (y : Sample A.n) (j : Fin k) (s : RoutesOf bg h₀ A.n) :=
  debitSum b₀ E ch Mp s.2 (M s.1 s.2 j) y

def total (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (M : Menu A bg h₀ k) (y : Sample A.n) :=
  ∑ j, ∑ s, line b₀ E ch Mp M y j s

def assigned (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (M : Menu A bg h₀ k) (y : Sample A.n) (ass : Owners A.n bg h₀ k ι)
    (o : ι) (H : Full A.n) :=
  ∑ t : Pass bg h₀ H, ∑ j, if ass H t j = some o then line b₀ E ch Mp M y j ⟨H,t⟩ else 0

include b₀ in
lemma total_assigned (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (M : Menu A bg h₀ k) (y : Sample A.n) (ass : Owners A.n bg h₀ k ι) :
    ∑ o, ∑ H, assigned b₀ E ch Mp M y ass o H ≤ total b₀ E ch Mp M y := by
  unfold total
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin k)),Fintype.sum_sigma]
  refine Finset.sum_le_sum fun H _ => ?_
  unfold assigned
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  cases ass H t j <;> simp

def Requests (M : Menu A bg h₀ k) (P : Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (y : Sample A.n) (ass : Owners A.n bg h₀ k ι) (o : ι)
    (J H : Full A.n) (b : ℝ≥0∞) :=
  ∃ (t : Pass bg h₀ H) (pr : P.Prescribed Mp) (j : Fin k),
    Agrees P t ∧ subgraph t = J ∧ Soft P t ∧ P.CompatibleIQ pr ((decode t).iq P) ∧
    ass H t j = some o ∧ Covers P t (M H t j) y (timesOf P bg ch.B (decode t) pr) b

def Offered (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (M : Menu A bg h₀ k) (y : Sample A.n)
    (ass : Owners A.n bg h₀ k ι) (o : ι) (b : ℝ≥0∞) (J H : Full A.n) :=
  ∃ (p : PinLedger.Plan H) (pr : (X y).Prescribed Mp), p.Valid bg (X y) ∧
    (X y).CompatibleIQ pr (p.iq (X y)) ∧
    loadCost (X y) bg err J H (timesOf (X y) bg ch.B p pr) b ≤
      assigned b₀ E ch Mp M y ass o H

include b₀ in
lemma offer (s : Stop.Usable (X y) ch C₀ C) (hy : y ∈ E)
    (g : Grown (X y) bg I J) (m : H ∈ retained (X y) ch J)
    (request : Requests m₀ (X y) ch Mp y owner o₁ J H b) :
    Offered b₀ E ch Mp m₀ y owner o₁ b J H := by
  obtain ⟨t,pr,j,a,rfl,k,cp,w,c⟩ := request
  obtain ⟨d,l⟩ := Agrees.buy s hy m a k (protected_cover b₀ (guard_of g a) c)
  refine ⟨decode t,pr,a.1.valid,cp,?_⟩
  have z : loadCost (X y) bg err (subgraph t) H (timesOf (X y) bg ch.B (decode t) pr) b ≤
      line b₀ E ch Mp m₀ y j ⟨H,t⟩ := by
    refine l.trans ?_
    exact Finset.single_le_sum (f:=fun d : Badge A t =>
      ticket X E ch Mp t d (protect b₀ t (m₀ H t j)) y) (fun _ _ => bot_le) (Finset.mem_univ d)
  unfold assigned
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ t))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
  simpa only [w,ite_true] using z

end
end NewtonI.Seed


