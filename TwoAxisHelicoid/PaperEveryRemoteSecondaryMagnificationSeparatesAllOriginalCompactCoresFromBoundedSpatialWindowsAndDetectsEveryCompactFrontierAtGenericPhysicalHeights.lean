import TwoAxisHelicoid.PaperEveryCenteredGenuineMinimalDiskWhoseGermIsNotInAPrescribedAffinePlaneFillsAUniformIntervalOfExactOriginalHeightsInEveryNeighborhoodEvenAtCriticalPoints
import TwoAxisHelicoid.PaperRawBlowdownHeightComponentUnbounded
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology ContDiff

theorem bounded_secondary_windows_at_a_remote_primary_center_eventually_avoid_every_fixed_original_compact_core
    (s:PaperSurface){l:Filter ℕ}{p:ℕ→s.carrier}{a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0)){w:E3}(nz:w≠0):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) q)
    Tendsto o l (𝓝 w) → ∀{C:Set s.carrier},IsCompact C → ∀{V:Set E3},IsCompact V →
      ∀ᶠ i in l,∀q:s.carrier,Z i q∈V→q∉C := by
  intro o Z here C cc V cv
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨A,ca⟩:=cc.exists_bound_of_continuousOn (f:=X) (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).continuousOn
  obtain ⟨B,bound⟩:=cv.isBounded.exists_norm_le
  have shr:Tendsto (fun i=>a i*A+t i*B) l (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const A).add (tz.mul_const B)
  have pos:=norm_pos_iff.mpr nz
  filter_upwards [here.norm.eventually_const_lt (half_lt_self pos),shr.eventually_lt_const (half_pos pos)] with i far near
  intro q vq cq
  have phys:t i • Z i q=a i • X q-o i:=by
    dsimp only [Z,X,o,Function.comp_apply,centeredCurvatureDilation]
    rw [map_smul,map_sub,smul_smul,show t i*(a i/t i)=a i by field_simp [(tp i).ne'],smul_sub]
  have eq:o i=a i • X q-t i • Z i q:=by rw [phys];abel
  have lb:=norm_sub_le (a i • X q) (t i • Z i q)
  rw [norm_smul (a i) (X q),norm_smul (t i) (Z i q),Real.norm_of_nonneg (ap i).le,Real.norm_of_nonneg (tp i).le,←eq] at lb
  linarith only [lb,mul_le_mul_of_nonneg_left (ca q cq) (ap i).le,mul_le_mul_of_nonneg_left (bound _ vq) (tp i).le,far,near]

/-- One remote core and one direction. The countable set of bad levels is
on the unscaled original surface; at each index it is carried by the actual
translation and positive dilation, including its moving height shift. -/
theorem bounded_remote_secondary_windows_have_original_frontier_crossings_at_all_but_countably_many_exact_heights
    (s:PaperSurface){l:Filter ℕ}{p:ℕ→s.carrier}{a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0)){w:E3}(nz:w≠0):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) q)
    Tendsto o l (𝓝 w) → ∀{m:E3},‖m‖=1 → ∀{V:Set E3},IsCompact V →
    ∀ᶠ i in l,∃B:Set ℝ,B.Countable ∧ ∀h∉B,∀q:s.carrier,Z i q∈V → inner ℝ m (Z i q)=h →
      ∃v:s.carrier,Z i v∈frontier V ∧ inner ℝ m (Z i v)=h := by
  intro o Z here m mu V cv
  obtain ⟨O,axis⟩:=exists_isometry_with_prescribed_third_coordinate m mu
  let T:=(surfaceCartesianEquiv.symm.trans O.toContinuousLinearEquiv).trans surfaceCartesianEquiv
  let F:HelicoidSpatialFrame:=⟨T,fun u v=>by
    have orth:=O.inner_map_map (coordinateToEuclidean u) (coordinateToEuclidean v)
    change (O (coordinateToEuclidean u)).ofLp ⬝ᵥ (O (coordinateToEuclidean v)).ofLp = u ⬝ᵥ v
    simpa only [inner_eq_dot,coordinateToEuclidean_apply,WithLp.ofLp_toLp] using orth,0⟩
  let h:=fun v:s.carrier=>F.homeo (s.position v) 2
  have chc:Continuous h:=(continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  have raw(q:s.carrier):inner ℝ m (coordinateToEuclidean (s.position q))=h q:=by
    change _=(0+T (s.position q)) 2
    rw [zero_add]
    exact (real_inner_comm (coordinateToEuclidean (s.position q)) m).trans (axis _).symm
  obtain ⟨C,cc,all⟩:=s.compact_core_meets_compact_regular_height_components
  obtain ⟨B,count,compact_hit⟩:=all F
  filter_upwards [bounded_secondary_windows_at_a_remote_primary_center_eventually_avoid_every_fixed_original_compact_core s ap tp az tz nz here cc cv] with i away
  let g:=fun c:ℝ=>(a i/t i)*(c-h (p i))
  have bp:=div_pos (ap i) (tp i)
  have eq(q:s.carrier):inner ℝ m (Z i q)=g (h q):=by
    dsimp only [Z,centeredCurvatureDilation,g]
    rw [map_smul,map_sub,real_inner_smul_right,inner_sub_right,raw,raw]
  have pr:IsProperMap (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) bp).isProperMap
  refine ⟨g '' B,count.image _,?_⟩
  intro c good q inside atq
  have hb:h q∉B:=fun mem=>good ⟨h q,mem,(eq q).symm.trans atq⟩
  let v:h ⁻¹' {h q}:=⟨q,rfl⟩
  by_contra missing
  have dis:∀z:h ⁻¹' {h q},Z i z∉frontier V:=fun z onbd=>missing ⟨z,onbd,(eq z).trans ((congrArg g z.property).trans ((eq q).symm.trans atq))⟩
  obtain ⟨cl,sub⟩:=compact_level_component_trapped_by_frontier (Z i) pr h chc cv v inside dis
  obtain ⟨z,zc,core⟩:=compact_hit _ hb v cl
  exact away _ (sub z zc) core
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_secondary_windows_at_a_remote_primary_center_eventually_avoid_every_fixed_original_compact_core
#print axioms TwoAxisHelicoid.Paper.bounded_remote_secondary_windows_have_original_frontier_crossings_at_all_but_countably_many_exact_heights
