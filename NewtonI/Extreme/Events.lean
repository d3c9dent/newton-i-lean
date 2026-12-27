import NewtonI.Extreme.Values

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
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
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

variable {x : State n}

def high (T z : ℝ) : Set (State n) :=
  domain T ∩ {x | z < inverse T x ∨ z < (vmax T x)^2}

lemma inv_sup (hn : 2 ≤ n) (ht : 0 ≤ T) (h : x ∈ domain T)
    (m : r ∈ gaps T x) : ((n:ℝ)*r)⁻¹ ≤ inverse T x := by
  have u : pmin T x ≤ r := csInf_le (compact_gaps (by omega) h).bddBelow m
  have p := pmin_pos hn ht h
  have q : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact (inv_le_inv₀ (mul_pos q (p.trans_le u)) (mul_pos q p)).mpr
    (mul_le_mul_of_nonneg_left u q.le)

lemma speed_sup (hn : 0 < n) (h : x ∈ domain T) (m : r ∈ speeds T x) :
    r^2 ≤ (vmax T x)^2 := by
  have u : r ≤ vmax T x := le_csSup (compact_speeds hn h).bddAbove m
  obtain ⟨i,t,_,e⟩ := m
  exact pow_le_pow_left₀ ((norm_nonneg _).trans_eq e) u _

theorem high_open (hn : 2 ≤ n) (ht : 0 ≤ T) (z : ℝ) :
    IsOpen (high (n:=n) T z) := by
  have o : 0 < n := by omega
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h,u|u⟩
  · obtain ⟨i,j,a,t,b,e⟩ := minimum hn ht h
    have c := continuousAt_evolve o b.1 (domain_anti b.2 h)
    have d : ContinuousAt (fun y => ‖diff (evolve t y) i j‖) x :=
      (((continuous_apply i).continuousAt.comp c).fst.sub
        ((continuous_apply j).continuousAt.comp c).fst).norm
    have q : ContinuousAt (fun y => ((n:ℝ)*‖diff (evolve t y) i j‖)⁻¹) x := by
      refine (continuousAt_const.mul d).inv₀ ?_
      dsimp only [Pi.mul_apply]
      rw [e]
      exact (mul_pos (Nat.cast_pos.mpr o) (pmin_pos hn ht h)).ne'
    have r : z < ((n:ℝ)*‖diff (evolve t x) i j‖)⁻¹ := by rw [e];exact u
    filter_upwards [(open_domain o ht).mem_nhds h,q.eventually (lt_mem_nhds r)] with y m v
    exact ⟨m,.inl (v.trans_le (inv_sup hn ht m ⟨i,j,a,t,b,rfl⟩))⟩
  obtain ⟨i,t,b,e⟩ := maximum o ht h
  have c := continuousAt_evolve o b.1 (domain_anti b.2 h)
  have q : ContinuousAt (fun y => ‖(evolve t y i).2‖^2) x :=
    ((continuous_apply i).continuousAt.comp c).snd.norm.pow 2
  have r : z < ‖(evolve t x i).2‖^2 := by rw [e];exact u
  filter_upwards [(open_domain o ht).mem_nhds h,q.eventually (lt_mem_nhds r)] with y m v
  exact ⟨m,.inr (v.trans_le (speed_sup o m ⟨i,t,b,rfl⟩))⟩

lemma gaps_sub (hn : 0 < n) (σ : Perm n) (x : State n) :
    gaps T (permute σ x) ⊆ gaps T x := by
  rintro r ⟨i,j,a,t,b,e⟩
  rw [evolve_permute hn b.1] at e
  exact ⟨σ i,σ j,σ.injective.ne a,t,b,e⟩

lemma speeds_sub (hn : 0 < n) (σ : Perm n) (x : State n) :
    speeds T (permute σ x) ⊆ speeds T x := by
  rintro r ⟨i,t,b,e⟩
  rw [evolve_permute hn b.1] at e
  exact ⟨σ i,t,b,e⟩

lemma high_symmetric (hn : 0 < n) (T z : ℝ) : SymmetricEvent (high (n:=n) T z) := by
  intro σ x
  have g := gaps_sub (T:=T) hn σ.symm (permute σ x)
  have s := speeds_sub (T:=T) hn σ.symm (permute σ x)
  rw [permute_inv] at g s
  simp only [high,mem_inter_iff,mem_ofPred_eq,domain_symmetric T σ x,inverse,pmin,vmax,
    Subset.antisymm (gaps_sub hn σ x) g,Subset.antisymm (speeds_sub hn σ x) s]


end
end NewtonI.Extreme

