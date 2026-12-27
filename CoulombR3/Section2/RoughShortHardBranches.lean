import CoulombR3.Section2.RoughShortSuccessor
import CoulombR3.Section2.RoughShortOrbit

open Set SimpleGraph MeasureTheory
open scoped ENNReal Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- When the hard pin lies between the predecessor time and the
successor time, the predecessor variation expands up to the successor.
A final short return from the successor preserves that expansion. -/
theorem RoughShortField.predecessor_then_successor {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {s e m t : ℝ}
    (hs : s ∈ Icc (-Tbar) T) (he : e ∈ Icc (-Tbar) T)
    (hm : m ∈ Icc (-Tbar) T) (ht : t ∈ Icc (-Tbar) T)
    (hmono : e ∈ uIcc s m)
    {g₁ g₂ g₃ : ℝ → R3} (hg₁ : IntegrableOn g₁ (Icc (-Tbar) T))
    (hg₂ : IntegrableOn g₂ (Icc (-Tbar) T)) (hg₃ : IntegrableOn g₃ (Icc (-Tbar) T))
    (shift next : PhasePoint) (x u v : R3)
    (hnear : |t-m| ≤ |m-s| / 2)
    (herr : (Real.exp (max 1 B.lip * (T - (-Tbar))))^3 * |t-m| ≤ |m-s| / 4) :
    let enter (u : R3) := (B.flow hs hg₁).atPhase (x,u) e + shift
    let atNext (u : R3) := (B.flow he hg₂).atPhase (enter u) m + next
    let X (u : R3) := (B.flow hm hg₃).atPhase (atNext u)
    (1 / 3 : ℝ) * |t-s| * ‖u-v‖ ≤ ‖(X u t).1 - (X v t).1‖ := by
  intro enter atNext X
  let G := Real.exp (max 1 B.lip * (T - (-Tbar)))
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hpos : (14 / 15 : ℝ) * |m-s| * ‖u-v‖ ≤ ‖(atNext u).1 - (atNext v).1‖ := by
    change _ ≤ ‖((B.flow he hg₂).atPhase (enter u) m).1 + next.1 -
      (((B.flow he hg₂).atPhase (enter v) m).1 + next.1)‖
    rw [add_sub_add_right_eq_sub]
    exact H.monotone_pin hs he hm hmono hg₁ hg₂ shift x u v
  have h₁ : ‖enter u-enter v‖ ≤ G * ‖u-v‖ := by
    have h := (B.flow_uniform_lip hs he hg₁).dist_le_mul (x,u) (x,v)
    rw [dist_eq_norm,dist_eq_norm] at h
    change ‖((B.flow hs hg₁).atPhase (x,u) e) + shift -
      (((B.flow hs hg₁).atPhase (x,v) e) + shift)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    have hx : ‖((x,u) : PhasePoint)-(x,v)‖ = ‖u-v‖ := by
      change ‖((x-x,u-v) : PhasePoint)‖ = _
      simp [Prod.norm_def]
    rwa [hx] at h
  have h₂ : ‖atNext u-atNext v‖ ≤ G * ‖enter u-enter v‖ := by
    have h := (B.flow_uniform_lip he hm hg₂).dist_le_mul (enter u) (enter v)
    rw [dist_eq_norm,dist_eq_norm] at h
    change ‖((B.flow he hg₂).atPhase (enter u) m) + next -
      (((B.flow he hg₂).atPhase (enter v) m) + next)‖ ≤ _
    rwa [add_sub_add_right_eq_sub]
  have hphase : ‖atNext u-atNext v‖ ≤ G^2 * ‖u-v‖ := by
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ hG).trans_eq (by ring))
  exact B.short_last_return hm ht hg₃ (atNext u) (atNext v) (norm_nonneg _)
    hpos hphase hnear (by simpa only [G, pow_succ'] using herr)

set_option maxHeartbeats 1000000 in
/-- Propagate the hard-kick error through the actual fixed successor
translation and forced flow. This bounds the error at the witness time,
rather than enlarging the hit radius by the elapsed time. -/
theorem RoughSpatialField.hard_successor_hit_transfer (B : RoughSpatialField)
    {a b s τ m t j H η K p : ℝ} {force g : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hs : s ∈ Icc a b) (hm : m ∈ Icc a b) (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hside : (j = τ + H ∧ j ≤ s ∧ j ≤ m) ∨ (j = τ - H ∧ s ≤ j ∧ m ≤ j))
    (hi : IntegrableOn force (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hI : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (q next : PhasePoint) (x u target : R3) (hx : ‖x‖ ≤ η)
    (hhit :
      let hn : IntegrableOn (fun t => -force t) (Icc a b) := hi.neg
      let entry := (B.flow hs hn).atPhase q τ
      let child := (B.flow hτ hi).atPhase (entry + (x,u)) m
      ‖((B.flow hm hg).atPhase (child+next) t).1 - target‖ ≤ p) :
    let hz : IntegrableOn (0 : ℝ → R3) (Icc a b) := integrableOn_zero
    let smoothEntry := (B.flow hs hz).atPhase q τ
    let kick := u + (2 : ℝ) • ∫ r in τ..j, force r
    let out := (B.flow hτ hz).atPhase (smoothEntry.1,smoothEntry.2+kick) m
    let D := b-a
    let L := Real.exp (D*(1+B.lip))
    let err := ((K*H + K*H*(D+2))*L + η + K*H*(D+2))*L + K*H
    ‖((B.flow hm hg).atPhase (out+next) t).1-target‖ ≤
      p + Real.exp (max 1 B.lip * D) * err := by
  intro hz smoothEntry kick out D L err
  let child := (B.flow hτ hi).atPhase ((B.flow hs hi.neg).atPhase q τ + (x,u)) m
  let Y := (B.flow hm hg).atPhase (child+next) t
  let Z := (B.flow hm hg).atPhase (out+next) t
  let G := Real.exp (max 1 B.lip * D)
  have hb := B.hard_outvelocity hH hη hK hs hm hτ hside hi hI htail q x u hx
  change ‖child.1-out.1‖ + ‖child.2-out.2‖ ≤ err at hb
  have he : ‖child-out‖ ≤ err := by
    rw [Prod.norm_def]
    change max ‖child.1-out.1‖ ‖child.2-out.2‖ ≤ err
    exact max_le (by linarith [norm_nonneg (child.2-out.2)])
      (by linarith [norm_nonneg (child.1-out.1)])
  have hl := (B.flow_uniform_lip hm ht hg).dist_le_mul (child+next) (out+next)
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub] at hl
  have hyz : ‖Y-Z‖ ≤ G*err := (show ‖Y-Z‖ ≤ G*‖child-out‖ from hl).trans
    (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _))
  have hpos : ‖Y.1 - Z.1‖ ≤ ‖Y-Z‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  change ‖Z.1-target‖ ≤ p + G*err
  change ‖Y.1-target‖ ≤ p at hhit
  calc
    _ ≤ ‖Z.1-Y.1‖ + ‖Y.1-target‖ := by
      rw [show Z.1-target = (Z.1-Y.1)+(Y.1-target) by abel]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [norm_sub_rev Z.1 Y.1,add_comm]
      exact add_le_add hhit (hpos.trans hyz)

set_option maxHeartbeats 2200000 in
/-- Haar averaging for an actual hard pin followed by a fixed successor.
The effective-kick error is propagated through the successor's actual
flow before the terminal hit is tested. -/
theorem rough_hard_successor_pin_orbit {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    (m : Icc (-Tbar) T) (next : PhasePoint) {gNext : ℝ → R3}
    (hNext : IntegrableOn gNext (Icc (-Tbar) T))
    (s τ : RoughPin → Icc (-Tbar) T) (j : RoughPin → ℝ) (q : RoughPin → PhasePoint)
    (force : RoughPin → ℝ → R3) (hi : ∀ pin, IntegrableOn (force pin) (Icc (-Tbar) T))
    (kick : RoughPin → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (hRoute : ∀ x ∈ good, ∀ t ∈ I x, (m : ℝ) ∈ uIcc (τ x : ℝ) t ∨
      (|t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 4))
    (target : RoughPin → ℝ → R3) (hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖target x t - target x r‖ ≤ W * |t-r|)
    (hdata : ∀ g x, act (g,x) ∈ E →
      x ∈ good ∧ A g (kick x) ∈ S x ∧
      let y := act (g,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A g (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∃ t ∈ I x, D ≤ |t - τ x| ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ m) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ (m : ℝ) ≤ j x)) ∧
        let hf : IntegrableOn (fun t => -force y t) (Icc (-Tbar) T) := (hi y).neg
        let entry := (B.flow (s x).property hf).atPhase (q x) (τ x)
        let child := (B.flow (τ x).property (hi y)).atPhase (entry + y.2) m
        ‖((B.flow m.property hNext).atPhase (child+next) t).1 - target x t‖ ≤ p) :
    let hz : IntegrableOn (0 : ℝ → R3) (Icc (-Tbar) T) := integrableOn_zero
    let launch (x : RoughPin) := (B.flow (s x).property hz).atPhase (q x) (τ x)
    let F (x : RoughPin) (u : R3) :=
      (B.flow m.property hNext).atPhase
        ((B.flow (τ x).property hz).atPhase ((launch x).1,(launch x).2+u) m + next)
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + Real.exp (max 1 B.lip * C) * (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    (∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W) →
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(1/3))^2 * (η/D)) * ν univ := by
  intro hz launch F C L η hηD hSpeed
  have hη : 0 < η := by
    dsimp [η,L,C]
    have hC : 0 ≤ T - -Tbar := sub_nonneg.mpr (h0.1.trans h0.2)
    positivity
  refine rough_hard_orbit_hit rot ν A act hact hinv hmul hiso hzero htrans kick hOrb
    hR₀ hη hηD (show (0 : ℝ) < 1/3 by norm_num) hW hE good hR
    (fun x => (τ x : ℝ)) S I (fun x u t => (F x u t).1) target ?_ ?_ hZ ?_
  · intro x hx u v t ht
    have h := Hf.pin_then_return (τ x).property m.property (hI x ht) hz hNext next
      (launch x).1 ((launch x).2+u) ((launch x).2+v) (hRoute x hx t ht)
    simpa only [F,add_sub_add_left_eq_sub] using h
  · intro x hx u hu t ht r hr
    have he (a : ℝ) (ha : a ∈ Icc (-Tbar) T) :
        (B.flow h0 hNext).atPhase (F x u 0) a = F x u a :=
      B.flow_restart m.property h0 ha hNext _
    have h := B.position_speed h0 hNext (F x u 0)
      (fun a ha => by rw [he a ha]; exact hSpeed x hx u hu a ha) ⟨t,hI x ht⟩ ⟨r,hI x hr⟩
    change ‖((B.flow h0 hNext).atPhase (F x u 0) t).1 -
      ((B.flow h0 hNext).atPhase (F x u 0) r).1‖ ≤ _ at h
    rwa [he t (hI x ht),he r (hI x hr)] at h
  · intro g x hx
    obtain ⟨hGood,hS,hForce,hTail,hPos,hKick,t,ht,hDist,hSide,hHit⟩ := hdata g x hx
    refine ⟨hGood,hS,t,ht,hDist,?_⟩
    have hh := B.hard_successor_hit_transfer hH hp.le hK (s x).property m.property (hI x ht) (τ x).property
      hSide (hi (act (g,x))) hNext hForce hTail (q x) next (act (g,x)).2.1 (act (g,x)).2.2
      (target x t) hPos hHit
    rw [hKick]
    exact hh

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2600000 in
/-- Integrate the ordinary predecessor of the hard pin when the
hard time is between the predecessor and fixed successor times.
The tested terminal orbit is the original three-leg trajectory. -/
theorem rough_predecessor_original_pin_bound (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) (g : RoughVertexForces V (-Tbar) T)
    (h0 : 0 ∈ Icc (-Tbar) T) (α : V → PhasePoint)
    (base : V → RoughPin) {v w y z : V}
    (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hy : 0 < U.dist root y)
    (hparent : treeParent U hU root w hw = v)
    (hparent' : treeParent U hU root y hy = w)
    (hopp : v ∉ (treePath U hU root z).support)
    (he : (base w).1 ∈ Icc (-Tbar) T) (hm : (base y).1 ∈ Icc (-Tbar) T)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ‖(F.vertexAt B h0 (g.integrable y) α y t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable z) α z t).2‖ ≤ W)
    (hhit : ∀ pin ∈ E,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      let m := (base y).1
      (base w).1 ∈ uIcc pin.1 m ∧
      ∃ t ∈ Icc 0 T, (|t-m| ≤ |m-pin.1|/2 ∧
          (Real.exp (max 1 B.lip * (T - (-Tbar))))^3 * |t-m| ≤ |m-pin.1|/4) ∧
        D ≤ |t-pin.1| ∧
        ‖(F.vertexAt B h0 (g.integrable y) α y t).1 -
          (F.vertexAt B h0 (g.integrable z) α z t).1‖ ≤ η) :
    ν E ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/D)) := by
  rw [← sub_neg_eq_add]
  apply rough_ordinary_pin_fiber hR ν μ hν hE
  intro a ha x
  let m := (base y).1
  let e := (base w).1
  let offset := (base w).2
  let next := (base y).2
  let j := treeParent U hU root v hv
  let F₀ := roughArrayForest U hU root g h0 ∅ base
  let P₀ := F₀.vertexAt B h0 (g.integrable j) α j a
  let Z (t : ℝ) := (F₀.vertexAt B h0 (g.integrable z) α z t).1
  let X (u : R3) (t : ℝ) := (B.flow hm (g.integrable y)).atPhase
    ((B.flow he (g.integrable w)).atPhase
      ((B.flow ha (g.integrable v)).atPhase (P₀ + (x,u)) e + offset) m + next) t
  let I := {t ∈ Icc (0 : ℝ) T |
    |t-m| ≤ |m-a|/2 ∧ (Real.exp (max 1 B.lip * (T - (-Tbar))))^3 * |t-m| ≤ |m-a|/4}
  let S := {u | ∀ t ∈ Icc (-Tbar) T, ‖(X u t).2‖ ≤ W}
  have hI : I ⊆ Icc (-Tbar) T := fun _ ht => ⟨h0.1.trans ht.1.1,ht.1.2⟩
  have hne : w ≠ v := by
    intro hh
    have hd := (treeParent_spec U hU root w hw).2
    rw [hparent,hh] at hd
    omega
  have hyv : y ≠ v := by
    intro hh
    have hd := (treeParent_spec U hU root w hw).2
    have hd' := (treeParent_spec U hU root y hy).2
    rw [hparent] at hd
    rw [hparent',hh] at hd'
    omega
  have hfix (pin : RoughPin) (t : ℝ) :=
    roughArrayForest_update_outside U hU root g B h0 base α pin hopp t
  have hx (u : R3) {t : ℝ} (ht : t ∈ Icc (-Tbar) T) :
      (roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0
        (g.integrable y) α y t = X u t := by
    have hpy : (Function.update base v (a,x,u)) y = (m,next.1,next.2) := Function.update_of_ne hyv _ _
    have hpw : (Function.update base v (a,x,u)) w = (e,offset.1,offset.2) := Function.update_of_ne hne _ _
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hy hm ht _ _ hpy,hparent']
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hw he hm _ _ hpw,hparent]
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hv ha he x u (Function.update_self ..)]
    rw [roughArrayForest_update_outside U hU root g B h0 base α (a,x,u)
      (rough_child_not_ancestor_of_parent U hU root v hv) a]

  by_cases hmass : ({u : R3 | (a,x,u) ∈ E} : Set R3).Nonempty
  · obtain ⟨u₀,hu₀⟩ := hmass
    have hz (t : ℝ) (ht : t ∈ Icc (-Tbar) T) :
        ‖(F₀.vertexAt B h0 (g.integrable z) α z t).2‖ ≤ W := by
      have h := (hspeed (a,x,u₀) hu₀ t ht).2
      rwa [hfix _ t] at h
    have hzlip (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
        ‖Z t - Z r‖ ≤ W * |t-r| :=
      B.position_speed h0 (g.integrable z) _ hz ⟨t,hI ht⟩ ⟨r,hI hr⟩
    have hmono : e ∈ uIcc a m := (hhit (a,x,u₀) hu₀).1
    have hExp (u v' : R3) (t : ℝ) (ht : t ∈ I) :
        (1 / 3 : ℝ) * |t-a| * ‖u-v'‖ ≤ ‖(X u t).1 - (X v' t).1‖ := by
      have h := H.predecessor_then_successor ha he hm (hI ht) hmono
        (g.integrable v) (g.integrable w) (g.integrable y) offset next
        (P₀.1+x) (P₀.2+u) (P₀.2+v') ht.2.1 ht.2.2
      have hh (r : R3) : P₀ + (x,r) = (P₀.1+x,P₀.2+r) := rfl
      simpa only [X,hh,e,m,add_sub_add_left_eq_sub] using h
    have hSpeed (u : R3) (hu : u ∈ S) (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
        ‖(X u t).1 - (X u r).1‖ ≤ W * |t-r| := by
      have h (q : ℝ) (hq : q ∈ Icc (-Tbar) T) :
          (B.flow h0 (g.integrable y)).atPhase (X u 0) q = X u q :=
        B.flow_restart hm h0 hq (g.integrable y) _
      have hl := B.position_speed h0 (g.integrable y) (X u 0)
        (fun q hq => by rw [h q hq]; exact hu q hq) ⟨t,hI ht⟩ ⟨r,hI hr⟩
      change ‖((B.flow h0 (g.integrable y)).atPhase (X u 0) t).1 -
        ((B.flow h0 (g.integrable y)).atPhase (X u 0) r).1‖ ≤ _ at hl
      rwa [h t (hI ht),h r (hI hr)] at hl
    have hb := roughPin_restricted_hit (R := R) (S := S) (X := fun u t => (X u t).1)
      hη hηD (show (0 : ℝ) < 1/3 by norm_num) hW hExp hSpeed hzlip
    apply (measure_mono ?_).trans hb
    intro u hu
    refine ⟨fun t ht => ?_,?_⟩
    · have hh := (hspeed (a,x,u) hu t ht).1
      rwa [hx u ht] at hh
    · obtain ⟨_,t,ht,hroute,hd,hh⟩ := hhit (a,x,u) hu
      have hmem : t ∈ I := ⟨ht,hroute⟩
      rw [hx u (hI hmem),hfix _ t] at hh
      exact ⟨t,hmem,hd,hh⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hmass,measure_empty]
    exact bot_le

end CoulombR3.Section2
