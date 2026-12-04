import TwoAxisHelicoid.PaperSpinRealModelSphereBlocks
import TwoAxisHelicoid.PaperSpinParamDiskSides
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace SpinHoledSphere
variable {J:Type} (B:SpinHoledSphere J)

theorem disk_annulus_core (i:J) {z:ℂ} (lo:B.cut i≤‖z‖) (hi:‖z‖≤(B.disk i).radius):
    (B.disk i).chart.symm z∈B.core:=by
  rintro h
  obtain ⟨j,w,hw,e⟩:=mem_iUnion.mp h
  have u:‖w‖<B.cut j:=by simpa only [mem_ball,dist_zero_right] using hw
  have wz:w∈closedBall (0:ℂ) (B.disk j).radius:=by simpa only [mem_closedBall,dist_zero_right] using (u.trans (B.margin j)).le
  have zz:z∈closedBall (0:ℂ) (B.disk i).radius:=by simpa only [mem_closedBall,dist_zero_right] using hi
  by_cases eq:j=i
  · subst j
    have same:w=z:=(B.disk i).chart.symm.toOpenPartialHomeomorph.injOn ((B.disk i).domain wz) ((B.disk i).domain zz) e
    exact u.not_ge (same ▸ lo)
  · exact Set.disjoint_left.mp (B.apart j i eq) ⟨w,wz,e⟩ ⟨z,zz,rfl⟩

theorem in_one_disk_near_circle (i:J) {p:SpinRiemannSphere} (hp:p∈B.circle i):
    ∀ᶠ q in 𝓝 p,q∈(B.disk i).disk (B.disk i).radius:=by
  obtain ⟨z,hz,rfl⟩:=hp
  let c:=(B.disk i).chart
  have n:‖z‖=B.cut i:=by simpa only [mem_sphere,dist_zero_right] using hz
  have zo:z∈ball (0:ℂ) (B.disk i).radius:=by simpa only [mem_ball,dist_zero_right,n] using B.margin i
  have domain:ball (0:ℂ) (B.disk i).radius⊆c.target:=ball_subset_closedBall.trans (B.disk i).domain
  have op:IsOpen (c.symm '' ball (0:ℂ) (B.disk i).radius):=c.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball domain
  exact Filter.mem_of_superset (op.mem_nhds (mem_image_of_mem c.symm zo)) (image_mono ball_subset_closedBall)

theorem only_hole_near_circle (i:J) {p:SpinRiemannSphere} (hp:p∈B.circle i):
    ∀ᶠ q in 𝓝 p,q∉B.openHole i → q∈B.core:=by
  filter_upwards [B.in_one_disk_near_circle i hp] with q near
  intro out holes
  obtain ⟨j,w,hw,e⟩:=mem_iUnion.mp holes
  by_cases same:j=i
  · subst j;exact out ⟨w,hw,e⟩
  · exact Set.disjoint_left.mp (B.apart j i same) ⟨w,(closedBall_subset_closedBall (B.margin j).le) (ball_subset_closedBall hw),e⟩ near

theorem one_seam_exterior_accumulates (i:J):∃p∈B.circle i,p∈closure (B.core∩((B.disk i).disk (B.cut i))ᶜ):=by
  let r:=B.cut i
  let d:=B.disk i
  let t:ℝ→SpinRiemannSphere:=fun v=>d.chart.symm (v:ℂ)
  have norm (v:ℝ) (hv:0≤v):‖(v:ℂ)‖=v:=by rw [Complex.norm_real,Real.norm_of_nonneg hv]
  have rp:0<r:=B.positive i
  have bd:(r:ℂ)∈sphere 0 r:=by rw [mem_sphere,dist_zero_right,norm r rp.le]
  have rt:(r:ℂ)∈d.chart.target:=d.domain ((closedBall_subset_closedBall (B.margin i).le) (sphere_subset_closedBall bd))
  have cont:ContinuousAt t r:=(d.chart.symm.toOpenPartialHomeomorph.continuousAt rt).comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hits:∀ᶠ v in 𝓝[>] r,t v∈B.core∩(d.disk r)ᶜ:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (B.margin i))] with v low high
    have a:r<v:=low
    have b:v<d.radius:=high
    have pos:0≤v:=(rp.trans a).le
    refine ⟨B.disk_annulus_core i (z:=(v:ℂ)) (by rw [norm v pos];exact a.le) (by rw [norm v pos];exact b.le),?_⟩
    rintro ⟨z,hz,eq⟩
    have vt:(v:ℂ)∈d.chart.target:=d.domain (by rw [mem_closedBall,dist_zero_right,norm v pos];exact b.le)
    have zz:z=(v:ℂ):=d.chart.symm.toOpenPartialHomeomorph.injOn (d.domain (closedBall_subset_closedBall (B.margin i).le hz)) vt eq
    have n:‖z‖≤r:=by simpa only [mem_closedBall,dist_zero_right] using hz
    rw [zz,norm v pos] at n;exact a.not_ge n
  refine ⟨t r,⟨r,bd,rfl⟩,?_⟩
  exact mem_closure_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) hits

end SpinHoledSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.only_hole_near_circle
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.one_seam_exterior_accumulates
