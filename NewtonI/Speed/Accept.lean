import NewtonI.Speed.Alarm

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 580000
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
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {a₀ : ℝ}

lemma saturated {N : ℝ} (p : 1 < N) (g : 1 ≤ R) (u : N^(1-ρ)*R^2 ≤ N^M) (bg : Background) :
    N^nu bg ≤ width bg N M ρ := by
  have j : N^(1-ρ) ≤ N^M :=
    (le_mul_of_one_le_right (Real.rpow_nonneg (zero_lt_one.trans p).le (1-ρ)) (one_le_pow₀ g)).trans u
  have a : 1-ρ ≤ M := le_of_not_gt fun z => (Real.rpow_lt_rpow_of_exponent_lt p z).not_ge j
  exact Real.rpow_le_rpow_of_exponent_le p.le (by linarith only [a,nu_pos bg])

lemma Alarm.young (a : Alarm P ρ h e f₁) (row : Row bg ρ h)
    (cal : Calibrated ch Mp C₀ a₀ A.n) (m : Physical.Matches bg A A.n)
    (s : Stop.Usable P ch C₀ C) (cap : 2*bg.M ≤ allowance bg A.n)
    (i : key e ∈ J.edgeSet) (j : key f₁ ∈ J.edgeSet) (k : Halt P bg J)
    (high : Maximal P J M) (p : 1/3 ≤ M+ρ) :
    ‖P.P.x e.l-P.P.x e.r‖ ≤ wide bg P.N M ρ := by
  obtain ⟨r,l,v,b⟩ := a.close
  have u₀ : P.N^(1-ρ)*r^2 ≤ P.N^M := by
    rcases v with b|b
    · exact b.trans ((Singles.edge_weight P e) ▸ high _ i)
    exact b.trans ((Singles.edge_weight P f₁) ▸ high _ j)
  have h := q_small (P:=P) l u₀ bg
  rcases b with g|⟨t,u,y⟩
  · rw [two_mul] at cap
    refine (norm_sub_le ..).trans ((add_le_add (P.init.compact _) (P.init.compact _)).trans ?_)
    rw [m.2.2.2.1]
    refine cap.trans (le_trans ?_ (wide_le P _ _ _))
    exact saturated P.G.N_one g u₀ bg
  have d : Drift P J (width bg P.N M ρ) := by
    have b := cal.room 0 (Nat.zero_le _) m P s.choice
    have w := (row.implies p).1
    exact fun v hv t ht => (bounded_row M s.stop ht
      (high.row k ((eta_small bg).trans w) hv)).trans (row_cost w row.pos P b)
  have a : J.Adj e.l e.r := i
  have c : Meet P (width bg P.N M ρ) e.l e.r := ⟨t,u,y.trans h⟩
  have r := c.all m d (width_pos P).le (J.edge_vert a) (J.edge_vert a.symm) P.P.zero
  rw [P.P.regular.initial] at r
  exact r.trans_eq ((mul_left_comm (amp bg) 10 _).trans (mul_assoc 10 _ _).symm)

lemma endpoints (t : Pass bg h₀ H) (i : key e ∈ (subgraph t).edgeSet) :
    ∃ u v : t.J.verts, code t u = e.l ∧ code t v = e.r :=
  by
    have k : (t.J.map H.hom).Adj e.l e.r := i
    exact VelocityTest.endpoints (i:=e.l) (j:=e.r) t (Subgraph.mem_edgeSet.mpr k)

end
end NewtonI.Speed




