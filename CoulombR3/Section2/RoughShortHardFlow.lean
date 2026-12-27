import CoulombR3.Section2.RoughShortFlow
import CoulombR3.Section2.RoughOutVelocity

open Set SimpleGraph MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The integral solution used in the pinned tree is a leg of the
hard-pin comparison. -/
noncomputable def RoughLeg.ofSpatialFlow (B : RoughSpatialField)
    {a b s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) (q : PhasePoint) :
    RoughLeg (Icc a b) B.value g := by
  let F := B.flow hs hg
  have hc := F.continuousOn q
  have hi := B.phase_integrable hg hc
  have hvalue : IntegrableOn (fun t => B.value t (F.atPhase q t).1) (Icc a b) := by
    have hh : IntegrableOn (fun t => (B.phase g t (F.atPhase q t)).2 - g t) (Icc a b) :=
      hi.snd.sub hg
    exact hh.congr_fun (fun r _ => add_sub_cancel_right (B.value r (F.atPhase q r).1) (g r)) measurableSet_Icc
  have hEq (u : ℝ) (hu : u ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      F.atPhase q t - F.atPhase q u = ∫ r in u..t, B.phase g r (F.atPhase q r) :=
    sub_eq_iff_eq_add.mpr ((F.restart_equation hs (fun _ h => B.phase_integrable hg h) q hu ht).trans (add_comm ..))
  refine ⟨fun t => (F.atPhase q t).1,fun t => (F.atPhase q t).2,
    continuous_fst.comp_continuousOn hc,continuous_snd.comp_continuousOn hc,
    fun u hu t ht => (hvalue.mono_set (uIcc_subset_Icc hu ht)).intervalIntegrable,?_,?_⟩
  · intro u hu t ht
    let fst := ContinuousLinearMap.fst ℝ R3 R3
    have hh := congrArg fst (hEq u hu t ht)
    rw [← fst.intervalIntegral_comp_comm ((hi.mono_set (uIcc_subset_Icc hu ht)).intervalIntegrable)] at hh
    exact hh
  · intro u hu t ht
    let snd := ContinuousLinearMap.snd ℝ R3 R3
    have hh := congrArg snd (hEq u hu t ht)
    rw [← snd.intervalIntegral_comp_comm ((hi.mono_set (uIcc_subset_Icc hu ht)).intervalIntegrable)] at hh
    exact hh

set_option maxHeartbeats 1600000 in
/-- The effective kick approximation for the same integral flow used
by the original pin recursion and by the short-hit bound. -/
theorem RoughSpatialField.hard_outvelocity (B : RoughSpatialField)
    {a b s τ t j H η K : ℝ} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hside : (j = τ + H ∧ j ≤ s ∧ j ≤ t) ∨ (j = τ - H ∧ s ≤ j ∧ t ≤ j))
    (hi : IntegrableOn force (Icc a b))
    (hI : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (p : PhasePoint) (x u : R3) (hx : ‖x‖ ≤ η) :
    let hn : IntegrableOn (fun t => -force t) (Icc a b) := hi.neg
    let hz : IntegrableOn (0 : ℝ → R3) (Icc a b) := integrableOn_zero
    let entry := (B.flow hs hn).atPhase p τ
    let child := (B.flow hτ hi).atPhase (entry + (x,u)) t
    let smoothEntry := (B.flow hs hz).atPhase p τ
    let kick := u + (2 : ℝ) • ∫ r in τ..j, force r
    let out := (B.flow hτ hz).atPhase (smoothEntry.1,smoothEntry.2+kick) t
    let D := b - a
    let G := Real.exp (D * (1 + B.lip))
    ‖child.1 - out.1‖ + ‖child.2 - out.2‖ ≤
      ((K*H + K*H*(D+2))*G + η + K*H*(D+2))*G + K*H := by
  intro hn hz entry child smoothEntry kick out D G
  let P := RoughLeg.ofSpatialFlow B hs hn p
  let Z := RoughLeg.ofSpatialFlow B hτ hi (entry + (x,u))
  let U := RoughLeg.ofSpatialFlow B hs hz p
  let V := RoughLeg.ofSpatialFlow B hτ hz (smoothEntry.1,smoothEntry.2+kick)
  have hinX : U.x s = P.x s := by
    change ((B.flow hs hz).atPhase p s).1 = ((B.flow hs hn).atPhase p s).1
    rw [(B.flow hs hz).initial hs,(B.flow hs hn).initial hs]
  have hinV : U.v s = P.v s := by
    change ((B.flow hs hz).atPhase p s).2 = ((B.flow hs hn).atPhase p s).2
    rw [(B.flow hs hz).initial hs,(B.flow hs hn).initial hs]
  have hxJump : ‖Z.x τ - P.x τ‖ ≤ η := by
    change ‖((B.flow hτ hi).atPhase (entry+(x,u)) τ).1 - entry.1‖ ≤ _
    rw [(B.flow hτ hi).initial hτ]
    change ‖entry.1 + x - entry.1‖ ≤ _
    simpa only [add_sub_cancel_left] using hx
  have hvJump : Z.v τ - P.v τ = u := by
    change ((B.flow hτ hi).atPhase (entry+(x,u)) τ).2 - entry.2 = u
    rw [(B.flow hτ hi).initial hτ]
    exact add_sub_cancel_left _ _
  have hxLaunch : V.x τ = U.x τ := by
    change ((B.flow hτ hz).atPhase _ τ).1 = smoothEntry.1
    rw [(B.flow hτ hz).initial hτ]
  have hvLaunch : V.v τ = U.v τ + kick := by
    change ((B.flow hτ hz).atPhase _ τ).2 = smoothEntry.2 + kick
    rw [(B.flow hτ hz).initial hτ]
  exact roughHard_outvelocity hH hη B.lip_nonneg hK hs ht hτ hside hi hI htail
    (fun t _ => B.value_lipschitz t) P Z U V u hinX hinV hxJump hvJump hxLaunch hvLaunch

/-- A witnessed hit of the true forced child on the same side of the
hard pin gives a hit for the smooth effective-kick launch, with the
explicit trajectory comparison added to the tolerance. -/
theorem RoughSpatialField.hard_terminal_hit_transfer (B : RoughSpatialField)
    {a b s τ t j H η K p : ℝ} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hside : (j = τ + H ∧ j ≤ s ∧ j ≤ t) ∨ (j = τ - H ∧ s ≤ j ∧ t ≤ j))
    (hi : IntegrableOn force (Icc a b))
    (hI : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (q : PhasePoint) (x u target : R3) (hx : ‖x‖ ≤ η)
    (hhit :
      let hn : IntegrableOn (fun t => -force t) (Icc a b) := hi.neg
      let entry := (B.flow hs hn).atPhase q τ
      ‖((B.flow hτ hi).atPhase (entry + (x,u)) t).1 - target‖ ≤ p) :
    let hz : IntegrableOn (0 : ℝ → R3) (Icc a b) := integrableOn_zero
    let smoothEntry := (B.flow hs hz).atPhase q τ
    let kick := u + (2 : ℝ) • ∫ r in τ..j, force r
    let out := (B.flow hτ hz).atPhase (smoothEntry.1,smoothEntry.2+kick) t
    let D := b-a
    let G := Real.exp (D*(1+B.lip))
    ‖out.1-target‖ ≤ p + (((K*H + K*H*(D+2))*G + η + K*H*(D+2))*G + K*H) := by
  intro hz smoothEntry kick out D G
  let child := (B.flow hτ hi).atPhase ((B.flow hs hi.neg).atPhase q τ + (x,u)) t
  have hb := B.hard_outvelocity hH hη hK hs ht hτ hside hi hI htail q x u hx
  change ‖child.1-out.1‖ + ‖child.2-out.2‖ ≤ _ at hb
  have hh : ‖out.1-target‖ ≤ ‖out.1-child.1‖ + ‖child.1-target‖ := by
    rw [show out.1-target = (out.1-child.1)+(child.1-target) by abel]
    exact norm_add_le _ _
  rw [norm_sub_rev out.1 child.1] at hh
  change ‖child.1-target‖ ≤ p at hhit
  linarith only [hb,hh,hhit,norm_nonneg (child.2-out.2)]

end CoulombR3.Section2
