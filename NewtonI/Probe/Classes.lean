import NewtonI.Probe.Tests

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

def slope (N : ℕ) (R : ℝ) := R*(probeLog N)^2
def ratio (W : ℝ) := (10*W)⁻¹
def delta (N : ℕ) (W : ℝ) := ratio W * (probeLog N)^(-2:ℝ)
def base (N : ℕ) (K : ℕ) (q : Settings) (W : ℝ) :=
  Real.exp ((W*price K q.K)*((q.b N)^30*probeLog N+(delta N W)⁻¹))

/-- A path class at a given scale, with the longer prefix and graph frozen. -/
def Class (q : Settings) (R u : ℝ) (X : Selection A k) :=
  X.R.q = q ∧ Eligible u (slope A.n R) X

def path (X : Selection A k) (hu : u ∈ X.P.J) (hR : 0 < R) (i : Fin k) : Path A.D.B R where
  s := u
  length := (X.P.full hu).2
  pos := hR
  X := X.X i
  V := X.V i
  x := (X.P.cX _).mono (X.sub hu)
  v := (X.P.cV _).mono (X.sub hu)

namespace Class
variable {X : Selection A k}
lemma time (h : Class q R u X) : u ∈ X.P.J := h.2.2.2.1
lemma down (h : Class q R u X) {v : ℝ} (hv : v ∈ Icc 0 u) : Class q R v X :=
  ⟨h.1,h.2.1,h.2.2.1,X.sub h.time hv,
    fun i _ ht => h.2.2.2.2 i _ (Icc_subset_Icc_right hv.2 ht)⟩

lemma slow (h : Class q R u X) (hR : 0 < R) (i : Fin k) :
    (path X h.time hR i).slow A.n :=
  fun _ ht _ hu => X.R.short_move h.2.1 h.2.2.1 _ (X.sub h.time hu) (X.sub h.time ht)
end Class

structure Ready (A : Cover.Family) (q : Settings) (K : ℕ) (R W : ℝ) : Prop where
  scaled : Scaled A.D.B A.n R
  cap : Curve.fastCost q.K ≤ probeCap K
  range : A.M+Trial.speedLimit q.K A.M A.H A.D.B.Emax + 12 ≤ probeCap K
  budget : K*A.b^100 + A.D.B.Emax ≤ probeH A.n / Real.sqrt R
  scale : A.b = q.b A.n
  cells : 8*(factor K)^2 ≤ A.b
  lower : (A.n:ℝ)⁻¹ ≤ delta A.n W
  upper : delta A.n W ≤ 1
  close : W * slope A.n R ≤ Real.sqrt R/8
  net : Uniform K A.D.B.L0 A.M A.D.B.Emax W

namespace Ready
variable (r : Ready A q K R W)
include r
lemma accepted (hk : k ≤ K) {X : Selection A k} (h : Class q R u X) (i : Fin k) :
    (path X h.time r.scaled.positive i).member A.n K := by
  refine ⟨h.time.1,k,X.group h.time,i,X.member h.2 i r.scaled.n r.scaled.ok.2.2.1 hk
    ?_ ?_ ?_,rfl,rfl⟩
  · rw [h.1]; exact r.cap
  · rw [Trial.Cvel,h.1]; exact r.range
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
      (pow_nonneg A.bp.le 100)) le_rfl) r.budget

lemma positions : W * delta A.n W * slope A.n R = R/10 := by
  have hW := zero_lt_one.trans_le r.net.large
  have hL := zero_lt_one.trans_le r.scaled.log
  rw [delta,ratio,slope,probe_rpow_neg_two_eq hL]
  field_simp

lemma cover (hk : k ≤ K) (hu : u ∈ A.I) :
    Covered (Class (A:=A) (k:=k) q R u) (base A.n K q W)
      (fun X Y => Close u (R/10) (Real.sqrt R/8) X Y) := by
  have hn : 3 ≤ (A.n:ℝ) := by exact_mod_cast (show 3 ≤ A.n by have := r.scaled.n; omega)
  have hh := r.net.fine hk A rfl rfl rfl hn r.cells hu r.scaled.ok.2.2.2.2.1
    r.lower r.upper (Class (A:=A) (k:=k) q R u)
    (K:=q.K) (fun _ h => ⟨by rw [h.1],h.2⟩)
  rw [r.scale] at hh
  exact hh.mono le_rfl (fun _ _ _ _ h => h.mono r.positions.le r.close)
end Ready


end
end NewtonI.Probe
