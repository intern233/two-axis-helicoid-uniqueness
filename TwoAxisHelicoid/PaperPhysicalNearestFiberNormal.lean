import TwoAxisHelicoid.PaperNearestDiskPushOffTransverse
import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
import TwoAxisHelicoid.PaperPlaqueNormalAngle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

theorem raw_nearest_connector_parallel {s:PaperSurface} {p:s.carrier} {t:ℝ} (tp:0<t)
    (n:E3) (unit:‖n‖=1) (orth:∀v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) n=0)
    {y:E3} (nearest:∀q:s.carrier,dist y (t • coordinateToEuclidean (s.position p))≤dist y (t • coordinateToEuclidean (s.position q))):
    ∃a:ℝ,y-t • coordinateToEuclidean (s.position p)=a • n:=by
  let e:=chartAt ℂ p
  let d:=fderiv ℝ (s.position ∘ e.symm) (e p)
  let T:=coordinateToEuclidean.comp d
  let F:=fun z:ℂ=>t • coordinateToEuclidean (s.position (e.symm z))
  have ep:p∈e.source:=mem_chart_source _ _
  have reg:=s.regular_charts p (e p) (e.map_source ep)
  have df:HasFDerivAt F (t • T) (e p):=(coordinateToEuclidean.hasFDerivAt.comp (e p) (reg.1.differentiableAt (by simp)).hasFDerivAt).const_smul t
  have inj:Injective (t • T):=by
    intro u w eq
    have e':t • T u=t • T w:=eq
    have tw:T u=T w:=(smul_right_injective _ tp.ne') e'
    exact reg.2 (surfaceCartesianEquiv.symm.injective tw)
  have tang (v:ℂ):inner ℝ n ((t • T) v)=0:=by
    change inner ℝ n (t • T v)=0
    rw [real_inner_smul_right]
    have h:inner ℝ n (T v)=0:=(real_inner_comm ..).trans (orth v)
    rw [h,mul_zero]
  have atp:F (e p)=t • coordinateToEuclidean (s.position p):=by simp only [F,e.left_inv ep]
  have min':∀ᶠ z in 𝓝 (e p),dist y (F (e p))≤dist y (F z):=Eventually.of_forall fun z=>atp.symm ▸ nearest (e.symm z)
  have nrm:=nearest_disk_connector_normal df.differentiableAt min'
  rw [df.fderiv,atp] at nrm
  exact ⟨_,tube_frame_parallel inj unit tang nrm⟩

theorem incompatible_parallel_chord {n m d:E3} (unit:‖m‖=1) (near:coreNormalDistance m n<1/16)
    (angle:|inner ℝ d n|≤‖d‖/4) (par:∃a:ℝ,d=a • m):d=0:=by
  obtain ⟨a,rfl⟩:=par
  have H:1/2≤|inner ℝ n m|:=(plaque_directed_normal_bounds unit near (by simp : ‖n-n‖<1/16)).1
  rw [real_inner_smul_left,abs_mul,show inner ℝ m n=inner ℝ n m from real_inner_comm ..,norm_smul,Real.norm_eq_abs,unit,mul_one] at angle
  have az:|a|=0:=by nlinarith only [angle,H,mul_le_mul_of_nonneg_left H (abs_nonneg a),abs_nonneg a]
  rw [abs_eq_zero.mp az,zero_smul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nearest_connector_parallel
#print axioms TwoAxisHelicoid.Paper.incompatible_parallel_chord
