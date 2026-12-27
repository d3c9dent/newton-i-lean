import CoulombR3.Section3.KickOrigin
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


namespace Kick
open Rotation
variable {N T ρ s t a : ℝ} {K J : KeplerSolution} {p z : RoughPin}


lemma rad_c (h : p ∈ domain N T) : ContinuousAt (radius N) p := by
  have v := h.1
  have w := norm_pos_iff.mpr h.2.2
  unfold radius
  have c := pre_cont
  fun_prop (disch := positivity)

def state (N T : ℝ) (u : RoughPin × ℝ) : R3 :=
  if h : u.1 ∈ domain N T then (exists_launch h).choose.z u.2 else 0

lemma Launch.eval (l : Launch N T p K) (ht : t ∈ Icc 0 T) :
    state N T (p,t) = K.z t := by
  rw [state,dite_eq_left l.fit]
  exact ((exists_launch l.fit).choose_spec.same l ht).1

def debt (K : KeplerSolution) (u : RoughPin × ℝ) :=
  ‖(pre u.1).2.1-K.z (anchor u.1)‖ + ‖u.1.2.2-K.v (anchor u.1)‖

lemma debt_c (k : K.T=T) (N : ℝ) :
    ContinuousOn (debt K) (domain N T ×ˢ Icc (0:ℝ) T) := by
  have c := (ac.comp (continuous_fst (X:=RoughPin) (Y:=ℝ))).continuousOn
    (s:=domain N T ×ˢ Icc (0:ℝ) T)
  have m : MapsTo (anchor ∘ Prod.fst) (domain N T ×ˢ Icc (0:ℝ) T) (Icc 0 K.T) :=
    fun _ h => k.symm ▸ at_pin h.1
  exact (((pre_cont.snd.fst.comp continuous_fst).continuousOn.sub
    (K.hz_cont.comp c m)).norm.add (continuous_fst.snd.snd.continuousOn.sub
      (K.hv_cont.comp c m)).norm)

theorem state_c (N T : ℝ) :
    ContinuousOn (state N T) (domain N T ×ˢ Icc 0 T) := by
  rintro ⟨p,t⟩ ⟨h,ht⟩
  obtain ⟨K,l⟩ := exists_launch h
  let S := domain N T ×ˢ Icc (0:ℝ) T
  let f := 𝓝[S] (p,t)
  have m : (p,t) ∈ S := ⟨h,ht⟩
  have a : Tendsto (debt K) f (𝓝 0) := by
    simpa only [debt,l.pos,l.vel,sub_self,norm_zero,zero_add] using
      (debt_c l.time N (p,t) m).tendsto
  let r := radius N p/2
  have pr : 0 < r := half_pos (rad h)
  have low : ∀ᶠ y : RoughPin × ℝ in f, r ≤ radius N y.1 :=
    ((rad_c h).tendsto.comp (continuous_fst.continuousWithinAt
      (s:=S) (x:=(p,t))).tendsto).eventually (le_mem_nhds (half_lt_self (rad h)))
  have b : Tendsto (fun y => ‖state N T y - K.z y.2‖) f (𝓝 0) := by
    have e := a.mul_const (growth N r T)
    rw [zero_mul] at e
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ e
    filter_upwards [low,show ∀ᶠ y in f, y ∈ S from self_mem_nhdsWithin] with y lo hy
    obtain ⟨J,o⟩ := exists_launch hy.1
    have b := stability o.time l.time (o.size.trans l.size.symm) pr
      (fun _ ht => ⟨lo.trans (o.lower ht),(half_le_self (rad h).le).trans (l.lower ht)⟩)
      (at_pin hy.1) hy.2
    rw [show state N T y = J.z y.2 from o.eval hy.2]
    apply (le_add_of_nonneg_right (norm_nonneg (J.v y.2-K.v y.2))).trans
    simpa only [err,o.pos,o.vel,debt,o.size] using b
  have zc : ContinuousOn K.z (Icc 0 T) := l.time ▸ K.hz_cont
  have e : Tendsto (fun y : RoughPin × ℝ => K.z y.2) f (𝓝 (K.z t)) :=
    (zc.comp continuous_snd.continuousOn (mapsTo_snd_prod ..) _ m).tendsto
  have s : Tendsto (fun y => state N T y - K.z y.2) f (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using b)
  have w := s.add e
  change Tendsto _ f (𝓝 (state N T (p,t)))
  simpa only [l.eval ht,sub_add_cancel,zero_add] using w

end Kick

end
end CoulombR3.Section3.TreeVolume
