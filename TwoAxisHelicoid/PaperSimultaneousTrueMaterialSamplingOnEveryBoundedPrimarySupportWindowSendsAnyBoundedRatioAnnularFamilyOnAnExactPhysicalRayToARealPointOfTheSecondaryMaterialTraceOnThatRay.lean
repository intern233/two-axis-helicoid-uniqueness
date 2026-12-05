import TwoAxisHelicoid.PaperACommonPhysicalScaleLimitOfHotPrimaryMarksAndActualTwiceRecenteredSynchedMaterialMarksRetainsTheTrueNormalizedPositionAndTheEntirePrescribedPositiveHeightInterval
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

theorem a_true_primary_ray_hit_in_every_shrinking_annulus_passes_to_an_exact_point_on_the_same_ray_of_the_original_secondary_material_trace_with_the_full_limiting_radial_bounds
    {M:Type*}(l:Ultrafilter ℕ)(Y:ℕ→M→E3){L:Set E3}{w v:E3}{t e A:ℕ→ℝ}
    (tp:∀i,0<t i)(tz:Tendsto t (l:Filter ℕ) (𝓝 0))(ez:Tendsto e (l:Filter ℕ) (𝓝 0))
    {J α:ℝ}(jp:0≤J)(aval:∀i,0≤A i)(atlim:Tendsto A (l:Filter ℕ) (𝓝 α))
    (one:∀i,∃r∈Icc (A i) (J*A i),w+(t i*r) • v∈L)
    (sample:∀ᶠ i in (l:Filter ℕ),∀q∈L,dist q w≤1 → ∃p:M,dist (Y i p) ((t i)⁻¹ • (q-w))≤2*e i):
    ∃r∈Icc α (J*α),r • v∈materialSetTrace l (fun i=>range (Y i)):=by
  classical
  choose R rb point using one
  have bounded:Icc 0 (J*(α+1))∈l.map R:=by
    change ∀ᶠ i in (l:Filter ℕ),R i∈Icc 0 (J*(α+1))
    filter_upwards [atlim.eventually_lt_const (show α<α+1 by linarith)] with i hi
    exact ⟨(aval i).trans (rb i).1,(rb i).2.trans (mul_le_mul_of_nonneg_left hi.le jp)⟩
  obtain ⟨r,_,cv⟩:=isCompact_Icc.ultrafilter_le_nhds' (l.map R) bounded
  have limit:Tendsto R (l:Filter ℕ) (𝓝 r):=cv
  have bounds:r∈Icc α (J*α):=⟨le_of_tendsto_of_tendsto atlim limit (Eventually.of_forall (fun i=>(rb i).1)),
    le_of_tendsto_of_tendsto limit (atlim.const_mul J) (Eventually.of_forall (fun i=>(rb i).2))⟩
  let q:=fun i=>w+(t i*R i) • v
  have qlim:Tendsto q (l:Filter ℕ) (𝓝 w):=by simpa only [q,zero_mul,zero_smul,add_zero] using (tendsto_const_nhds (x:=w)).add ((tz.mul limit).smul (tendsto_const_nhds (x:=v)))
  have poslim:Tendsto (fun i=>R i • v) (l:Filter ℕ) (𝓝 (r • v)):=limit.smul tendsto_const_nhds
  have sm:∀ᶠ i in (l:Filter ℕ),dist (q i) w≤1:=(Metric.tendsto_nhds.mp qlim 1 zero_lt_one).mono fun _ hi=>hi.le
  refine ⟨r,bounds,?_⟩
  intro U nb
  obtain ⟨d,dp,inside⟩:=Metric.mem_nhds_iff.mp nb
  filter_upwards [sample,sm,(Metric.tendsto_nhds.mp poslim (d/2) (half_pos dp)),ez.eventually_lt_const (show 0<d/4 by linarith)] with i obs qi near small
  obtain ⟨p,pb⟩:=obs _ (point i) qi
  have res:(t i)⁻¹ • (q i-w)=R i • v:=by dsimp only [q];rw [add_sub_cancel_left,smul_smul,←mul_assoc,inv_mul_cancel₀ (tp i).ne',one_mul]
  change dist (Y i p) ((t i)⁻¹ • (q i-w))≤2*e i at pb
  rw [res] at pb
  exact ⟨Y i p,mem_range_self _,inside (mem_ball.mpr ((dist_triangle _ (R i • v) _).trans_lt (by linarith only [pb,near,small])))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_primary_ray_hit_in_every_shrinking_annulus_passes_to_an_exact_point_on_the_same_ray_of_the_original_secondary_material_trace_with_the_full_limiting_radial_bounds
