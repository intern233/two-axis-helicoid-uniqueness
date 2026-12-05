import TwoAxisHelicoid.PaperTrueAxialDiskHeightsConcentrateAtBothBoundaryPlanes
import Mathlib.Analysis.Complex.Harmonic.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology NNReal
/-- The entire limiting angular distribution, tested against arbitrary
Lipschitz observations, is the two-point measure with barycenter equal
to the physical height of the center of the disk. -/
theorem a_two_face_harmonic_disk_has_the_exact_two_atom_angular_distribution
    {h:ℂ→ℝ}{lo hi:ℝ}(ph:HarmonicOnNhd h complexUnitDisk)
    (range:∀z∈complexUnitDisk,h z∈Ioo lo hi)
    (concentration:Tendsto (fun r=>Real.circleAverage (fun z=>min (h z-lo) (hi-h z)) 0 r) (𝓝[<] (1:ℝ)) (𝓝 0))
    {f:ℝ→ℝ}{L:ℝ≥0}(lip:LipschitzWith L f):
    Tendsto (fun r=>Real.circleAverage (fun z=>f (h z)) 0 r) (𝓝[<] (1:ℝ))
      (𝓝 (((hi-h 0)/(hi-lo))*f lo+((h 0-lo)/(hi-lo))*f hi)):=by
  have order:=lt_trans (range 0 (by simp)).1 (range 0 (by simp)).2
  let s:=(f hi-f lo)/(hi-lo)
  let a:=fun v:ℝ=>f lo+s*(v-lo)
  let e:=fun z=>f (h z)-a (h z)
  let b:=fun z=>min (h z-lo) (hi-h z)
  let K:ℝ:=L+|s|
  have end0:a lo=f lo:=by simp [a]
  have end1:a hi=f hi:=by dsimp [a,s];rw [div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')];ring
  have compare(y v:ℝ)(eq:a v=f v):|f y-a y|≤K*|y-v|:=by
    have bound:|f y-f v|≤(L:ℝ)*|y-v|:=by simpa only [Real.dist_eq] using lip.dist_le_mul y v
    have linear:a y-a v=s*(y-v):=by dsimp [a];ring
    have id:f y-a y=(f y-f v)-(a y-a v):=by rw [eq];ring
    rw [id]
    calc
      _≤|f y-f v|+|a y-a v|:=abs_sub _ _
      _≤(L:ℝ)*|y-v|+|s| *|y-v|:=by rw [linear,abs_mul];linarith
      _=_:=by dsimp [K];ring
  have point(z:ℂ)(hz:z∈complexUnitDisk):|e z|≤K*b z:=by
    rcases le_total (h z-lo) (hi-h z) with l|g
    · rw [show b z=h z-lo from min_eq_left l];simpa only [e,abs_of_pos (sub_pos.mpr (range z hz).1)] using compare (h z) lo end0
    · rw [show b z=hi-h z from min_eq_right g];simpa only [e,abs_of_neg (sub_neg.mpr (range z hz).2),neg_sub] using compare (h z) hi end1
  have avg(r:ℝ)(rp:0<r)(r1:r<1):
      |Real.circleAverage (fun z=>f (h z)) 0 r-a (h 0)|≤K*Real.circleAverage b 0 r:=by
    have inner:closedBall (0:ℂ) r⊆complexUnitDisk:=closedBall_subset_ball r1
    have sc:ContinuousOn h (sphere 0 r):=fun z hz=>(ph _ (inner (sphere_subset_closedBall hz))).1.continuousAt.continuousWithinAt
    have bc:ContinuousOn b (sphere 0 r):=by
      let q:=fun z:ℂ=>(h z-lo,hi-h z)
      have cq:ContinuousOn q (sphere 0 r):=(sc.sub continuousOn_const).prodMk (continuousOn_const.sub sc)
      exact continuous_min.comp_continuousOn (f:=q) cq
    have ax:Continuous a:=continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have ec:ContinuousOn e (sphere 0 r):=(lip.continuous.comp_continuousOn sc).sub (ax.comp_continuousOn sc)
    have ei:=ec.circleIntegrable rp.le
    have bi:CircleIntegrable (fun z=>K*b z) 0 r:=(continuousOn_const.mul bc).circleIntegrable rp.le
    have bound(z:ℂ)(zs:z∈sphere (0:ℂ) |r|):|e z|≤K*b z:=point z (inner (sphere_subset_closedBall (by rwa [abs_of_pos rp] at zs)))
    have up:=Real.circleAverage_mono ei bi (fun z hz=>(abs_le.mp (bound z hz)).2)
    have low:=Real.circleAverage_mono bi.neg ei (fun z hz=>(abs_le.mp (bound z hz)).1)
    have km:Real.circleAverage (fun z=>K*b z) 0 r=K*Real.circleAverage b 0 r:=Real.circleAverage_fun_smul (a:=K) (f:=b)
    rw [show Real.circleAverage e 0 r=Real.circleAverage (fun z=>f (h z)) 0 r-Real.circleAverage (fun z=>a (h z)) 0 r from
      Real.circleAverage_fun_sub (lip.continuous.comp_continuousOn sc |>.circleIntegrable rp.le) (ax.comp_continuousOn sc |>.circleIntegrable rp.le)] at up low
    have ah:HarmonicOnNhd (fun z=>a (h z)) (closedBall 0 |r|):=by
      rw [abs_of_pos rp]
      intro z hz
      exact (harmonicAt_const (f lo)).add (((ph z (inner hz)).sub (harmonicAt_const lo)).const_smul (c:=s))
    have mean:=ah.circleAverage_eq
    rw [mean,km] at up
    have neg:Real.circleAverage (-(fun z=>K*b z)) 0 r= -Real.circleAverage (fun z=>K*b z) 0 r:=by
      change Real.circleAverage (fun z=> -(K*b z)) 0 r= -Real.circleAverage (fun z=>K*b z) 0 r
      simpa only [neg_one_smul] using Real.circleAverage_fun_smul (a:=(-1:ℝ)) (f:=fun z=>K*b z) (c:=(0:ℂ)) (R:=r)
    rw [mean,neg,km] at low
    exact abs_le.mpr ⟨low,up⟩
  have equal:a (h 0)=((hi-h 0)/(hi-lo))*f lo+((h 0-lo)/(hi-lo))*f hi:=by
    dsimp [a,s]
    field_simp [sub_ne_zero.mpr order.ne']
    ring
  rw [←equal]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have small:Tendsto (fun r=>K*Real.circleAverage b 0 r) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [mul_zero] using concentration.const_mul K
  filter_upwards [small (Iio_mem_nhds ep),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with r less r1 rp
  rw [Real.dist_eq]
  exact (avg r rp r1).trans_lt less
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_two_face_harmonic_disk_has_the_exact_two_atom_angular_distribution
