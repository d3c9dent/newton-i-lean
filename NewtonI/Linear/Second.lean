import NewtonI.Linear.Duhamel

/-! The velocity-impulse to position map and full phase transfer for
a time-dependent second-order system x''=L(t)x. -/
open MeasureTheory Set Function
open scoped Topology
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ}

def phase (L : Endo E) : Endo (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod (L.comp (ContinuousLinearMap.fst ℝ E E))

lemma phase_apply (L : Endo E) (z : E × E) : phase L z = (z.2,L z.1) := rfl

structure System (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  span : a ≤ b
  L : ℝ → Endo E
  cont : ContinuousOn L (Icc a b)

namespace System
variable [FiniteDimensional ℝ E] [CompleteSpace E] (S : System a b E)

omit [CompleteSpace E] in
lemma phase_cont : ContinuousOn (fun t => phase (S.L t)) (Icc a b) :=
  continuousOn_clm_apply.mpr fun _ => continuousOn_const.prodMk (S.cont.clm_apply continuousOn_const)

def frame := Frame.build S.span S.phase_cont
def transfer (t s : ℝ) : Endo (E × E) := S.frame.map t s
def response (t s : ℝ) : Endo E :=
  (ContinuousLinearMap.fst ℝ E E).comp ((S.transfer t s).comp (ContinuousLinearMap.inr ℝ E E))
def X (s : ℝ) (z : E × E) (t : ℝ) := (S.transfer t s z).1
def V (s : ℝ) (z : E × E) (t : ℝ) := (S.transfer t s z).2

lemma response_apply (s t : ℝ) (z : E) : S.response t s z = S.X s (0,z) t := rfl
lemma at_start (hs : s ∈ Icc a b) (z : E × E) : S.transfer s s z = z :=
  S.frame.map_start hs z
lemma pos_start (hs : s ∈ Icc a b) (z : E × E) : S.X s z s = z.1 := by rw [X,S.at_start hs]
lemma vel_start (hs : s ∈ Icc a b) (z : E × E) : S.V s z s = z.2 := by rw [V,S.at_start hs]

lemma Dphase (s : ℝ) (z : E × E) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => S.transfer t s z) (S.V s z t,S.L t (S.X s z t)) (Icc a b) t :=
  S.frame.dmap_apply s ht z

lemma DX (s : ℝ) (z : E × E) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (S.X s z) (S.V s z t) (Icc a b) t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (S.Dphase s z ht)
lemma DV (s : ℝ) (z : E × E) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (S.V s z) (S.L t (S.X s z t)) (Icc a b) t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (S.Dphase s z ht)
lemma cx (s : ℝ) (z : E × E) : ContinuousOn (S.X s z) (Icc a b) :=
  fun _ h => (S.DX s z h).continuousWithinAt
lemma cv (s : ℝ) (z : E × E) : ContinuousOn (S.V s z) (Icc a b) :=
  fun _ h => (S.DV s z h).continuousWithinAt

lemma transfer_ct (t : ℝ) : ContinuousOn (S.transfer t) (Icc a b) :=
  continuousOn_const.clm_comp S.frame.cy

lemma response_ct (t : ℝ) : ContinuousOn (S.response t) (Icc a b) :=
  continuousOn_const.clm_comp ((S.transfer_ct t).clm_comp continuousOn_const)

theorem unique (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x v : ℝ → E}
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u)
    (dv : ∀ u ∈ uIcc s t, HasDerivWithinAt v (S.L u (x u)) (uIcc s t) u) :
    (x t,v t) = S.transfer t s (x s,v s) :=
  S.frame.unique (x:=fun u => (x u,v u)) hs ht (fun u h => (dx u h).prodMk (dv u h))

theorem forced (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x v g : ℝ → E}
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u)
    (dv : ∀ u ∈ uIcc s t, HasDerivWithinAt v (S.L u (x u)+g u) (uIcc s t) u)
    (hg : ContinuousOn g (uIcc s t)) :
    (x t,v t) = S.transfer t s (x s,v s) + ∫ u in s..t, S.transfer t u (0,g u) := by
  refine S.frame.duhamel (x:=fun u => (x u,v u)) (g:=fun u => (0,g u)) hs ht ?_
    (continuousOn_const.prodMk hg)
  intro u hu
  refine ((dx u hu).prodMk (dv u hu)).congr_deriv ?_
  change _ = (v u+0,S.L u (x u)+g u)
  rw [add_zero]

theorem forced_pos (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x v g : ℝ → E}
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u)
    (dv : ∀ u ∈ uIcc s t, HasDerivWithinAt v (S.L u (x u)+g u) (uIcc s t) u)
    (hg : ContinuousOn g (uIcc s t)) :
    x t = S.X s (x s,v s) t + ∫ u in s..t, S.response t u (g u) := by
  have hi := (S.transfer_ct t).mono (uIcc_subset_Icc hs ht)
  have hc : ContinuousOn (fun u => S.transfer t u (0,g u)) (uIcc s t) :=
    hi.clm_apply (continuousOn_const.prodMk hg)
  have he := congrArg (ContinuousLinearMap.fst ℝ E E) (S.forced hs ht dx dv hg)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ hc.intervalIntegrable] at he
  exact he

end System
end
end NewtonI.Linear
