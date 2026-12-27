import NewtonI.Specification
import NewtonI.Independent

/-!
# From the particle estimates to the independent Mathlib statement

Every object in the conclusion of the final theorem is defined in a file
that imports only Mathlib. Here we identify them with the objects used
in the proof, including trajectories on every regular prefix.
-/
open MeasureTheory Function Set Filter
open scoped Classical ContDiff ENNReal Topology BoundedContinuousFunction
namespace NewtonI.Specification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3800

variable {n k : ℕ} {T t c C ε : ℝ}

lemma vectorField_eq (x : State n) : vectorField x = Particles.rhs x := by
  funext i
  exact Prod.ext rfl (Statement.acc_no_self x i).symm

lemma regular_eq : regular (n:=n) = Particles.Regular := by
  funext x S z
  apply propext
  unfold regular
  simp only [vectorField_eq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.initial,h.deriv,h.apart⟩⟩

lemma life_eq : lifetime (n:=n) = Particles.lifetime := by
  funext x
  unfold lifetime
  rw [regular_eq]
  rfl

private def chosen (p : (ℝ → State n) → Prop) (t : ℝ) : State n :=
  if h : ∃ z, p z then h.choose t else 0

lemma at_eq : atTime (n:=n) = Particles.evolve := by
  funext t x
  change chosen (regular x t) t = chosen (Particles.Regular x t) t
  rw [regular_eq]

lemma paths_eq (hn : 0 < n) : paths (n:=n) = Particles.paths hn := by
  funext S x i
  by_cases h : x ∈ Particles.domain S
  · have h' : ∃ z, regular x S z := by rw [regular_eq]; exact h
    have e (z) : regular x S z → Particles.Regular x S z := by rw [regular_eq]; exact id
    have g := e h'.choose h'.choose_spec
    apply ContinuousMap.ext
    intro t
    rw [paths,dite_eq_left h',Particles.paths,Particles.path_eval hn i h t,g.evolve_eq hn t.property]
    rfl
  have e : ¬∃ z, regular x S z := by rw [regular_eq]; exact h
  rw [paths,dite_eq_right e,Particles.paths,Particles.path,dite_eq_right h]

theorem physical : PhysicalFlow := by
  intro n hn x
  simp only [life_eq,at_eq,paths_eq hn,regular_eq]
  refine ⟨Particles.lifetime_eq_zero_iff hn,?_⟩
  intro T ht
  refine ⟨?_,fun _ g _ a => g.evolve_eq hn a,?_,Particles.measurable_evolve hn ht,
    Particles.paths_measurable hn ht⟩
  · unfold Particles.lifetime
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨⟨S,_,h⟩,e⟩
      exact ⟨S,(ENNReal.ofReal_lt_ofReal_iff'.mp e).1,h⟩
    rintro ⟨S,s,h⟩
    exact ⟨⟨S,ht.trans s.le,h⟩,(ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt s)).mpr s⟩
  · exact fun h i t => Particles.path_eval hn i ((Particles.lifetime_gt_iff hn ht).mp h) t

lemma pmin_eq : pmin (n:=n) = Extreme.pmin := by
  funext t x
  unfold pmin
  rw [at_eq]
  rfl

lemma vmax_eq : vmax (n:=n) = Extreme.vmax := by
  funext t x
  unfold vmax
  rw [at_eq]
  rfl

lemma vlasov_of_continuum {g : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Phase → Phase} {χ : Phase → Path T} (a : Statement.Continuum g T f Φ χ) :
    Vlasov g T f Φ χ :=
  ⟨a.initial,a.smooth,a.probability,a.convolution,a.vlasov,a.start,a.positions,
    a.velocities,a.marginal,a.path,a.observable⟩

section Transport
variable {X : Type} [MetricSpace X] [MeasurableSpace X]

omit [MetricSpace X] in
private lemma plans (μ ν : Measure X) (F : Measure (X × X) → ℝ≥0∞) :
    (⨅ π : {π : Measure (X × X) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν}, F π.val) =
    ⨅ π : NewtonI.Transport.Joint μ ν, F π.P := by
  let Raw := {π : Measure (X × X) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν}
  apply le_antisymm
  · exact le_iInf fun π : NewtonI.Transport.Joint μ ν =>
      iInf_le (fun q : Raw => F q.val) ⟨π.P,π.left,π.right⟩
  exact le_iInf fun π : Raw =>
    iInf_le (fun q : NewtonI.Transport.Joint μ ν => F q.P) ⟨π.val,π.property.1,π.property.2⟩

lemma cost_eq (μ ν : Measure X) : wCost μ ν = Statement.infCost μ ν :=
  plans μ ν (fun π => ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π)

lemma bound_eq (μ ν : Measure X) :
    twoSided n c C μ ν = Statement.scale n c C μ ν := by
  unfold twoSided W₂
  rw [cost_eq]
  rfl

end Transport

lemma sample_ok {g : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Phase → Phase} {χ : Phase → Path T} {x : State n}
    (hn : 0 < n) (a : Statement.OneSample g f Φ χ c C ε hn x) :
    simultaneous g f Φ χ c C ε x := by
  unfold simultaneous labelError
  simp only [life_eq,at_eq,paths_eq hn,pmin_eq,vmax_eq,bound_eq]
  exact ⟨a.1,a.2.2⟩

lemma observed_eq {X : Type} [MeasurableSpace X] (g : Phase → ℝ) (t : ℝ) (hk : k ≤ n)
    (a : State n → Fin n → X) : observed g t hk a = Statement.observed g t hk a := by
  unfold observed
  rw [life_eq]
  rfl

lemma time_eq (g : Phase → ℝ) (f : ℝ → Phase → ℝ) (T : ℝ) (hk : k ≤ n) :
    timeTV g f T hk = Statement.timeTV g f T hk := by
  unfold timeTV
  simp only [observed_eq,at_eq]
  rfl

lemma probability_eq (g : Phase → ℝ) (χ : Phase → Path T) (k : ℕ) (r : ℝ) :
    probabilityOfError g χ k r = Statement.pathError g χ k r := by
  funext n
  unfold probabilityOfError Statement.pathError
  by_cases h : 0 < n ∧ k ≤ n
  · rw [dite_eq_left h,dite_eq_left h,life_eq,paths_eq h.1]
    rfl
  rw [dite_eq_right h,dite_eq_right h]

lemma fixed_paths {g : Phase → ℝ} {χ : Phase → Path T}
    (a : Statement.FixedPaths g χ k) : trajectories g χ k := by
  obtain ⟨prod,err,weak,tv⟩ := a
  refine ⟨prod,fun r h => ?_,fun φ => ?_,fun n hn hk => ?_⟩
  · rw [probability_eq]
    exact err r h
  · refine (weak φ).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    by_cases h : 0 < n ∧ k ≤ n
    · rw [dite_eq_left h,dite_eq_left h,observed_eq,paths_eq h.1]
    rw [dite_eq_right h,dite_eq_right h]
  · have hp : 0 < n := by omega
    rw [observed_eq,paths_eq hp]
    exact tv n hn hk hp

/-- The Newtonian limit, with the entire target defined over Mathlib. -/
theorem verified : TheoremA := by
  refine ⟨physical,?_⟩
  intro g hcompact hsmooth hnonneg hmass
  obtain ⟨hw,f,H⟩ := independent_physical_phases g hcompact hsmooth hnonneg hmass
  refine ⟨hw,f,?_⟩
  intro T ht hu
  obtain ⟨Φ,χ,v,facts,est⟩ := H T ht hu
  refine ⟨Φ,χ,vlasov_of_continuum v,facts,?_⟩
  intro ε he he'
  obtain ⟨c,d,C,hc,hd,hC,⟨m,hm,u⟩,q⟩ := est ε he he'
  refine ⟨c,d,C,hc,hd,hC,⟨m,hm,?_⟩,fun k hk => fixed_paths (q k hk)⟩
  intro n hn
  have hn₂ := hm.trans hn
  obtain ⟨⟨G,mg,sg,pg,good⟩,tv,peak⟩ := u n hn
  refine ⟨⟨G,mg,sg,pg,fun x hx => sample_ok (by omega) (good x hx)⟩,?_,?_⟩
  · intro k hk kn
    rw [time_eq]
    exact tv k hk kn
  intro z hz
  unfold failure peakEvent
  simp only [life_eq,pmin_eq,vmax_eq]
  obtain ⟨a,b,r⟩ := tail_events hn₂ ht.le z
  exact ⟨a,b,r,peak z hz⟩

end
end NewtonI.Specification
