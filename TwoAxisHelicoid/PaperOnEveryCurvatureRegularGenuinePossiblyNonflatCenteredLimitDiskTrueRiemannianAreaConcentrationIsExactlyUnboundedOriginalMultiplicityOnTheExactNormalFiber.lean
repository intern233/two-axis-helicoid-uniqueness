import TwoAxisHelicoid.PaperAtAnyCurvatureRegularConcentrationPointOfMovingOriginalWindowsTheExactNormalFiberHasArbitrarilyManyActualOriginalSheetsInEverySmallHeightInterval
import TwoAxisHelicoid.PaperAllActualOriginalNormalsNearEveryCurvatureRegularPointOfAnyCenteredGenuineLimitDiskConvergeLocallyToItsUnorientedTangentNormalWithoutAnAtlas
import TwoAxisHelicoid.PaperAtAnyCurvatureRegularPointWhereArbitrarilyManyOriginalSheetsMeetOneShortTransverseLineAtArbitraryMovingCentersTheActualOriginalRiemannianAreaDiverges
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory Manifold
open scoped RealInnerProductSpace Topology ContDiff Manifold ENNReal
/-- On each true regular patch of arbitrary translated original dilations, area
diverges in every neighborhood precisely when its exact normal line meets
arbitrarily many original sheets near the given point along the same filter. -/
theorem CenteredOriginalLimitDisk.actual_area_concentration_iff_unbounded_original_normal_fiber_at_any_curvature_regular_patch_point
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let x:=coordinateToEuclidean (Q.position u)
    let n:=euclideanUnitChartNormal Q.position u
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    (x∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ) ↔
      UnboundedHeightMultiplicity (l:Filter ℕ) (fun i t=>x+t • n∈range (Z i))) := by
  intro Y Z x n reg
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>x+T i (q i)
  have expr(i:ℕ)(v:s.carrier): Z i v=T i v-T i (q i):=by dsimp only [Z,Y,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier):dist (T i v) (c i)=dist (Z i v) x:=by
    rw [expr,dist_eq_norm,dist_eq_norm]
    congr 1
    dsimp only [c];abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=reg
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v ▸ inn)⟩
  obtain ⟨cont,one,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨v,vp,angle⟩:=Q.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound finer bp normal iu reg (1/4) (by norm_num)
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  have ang:∃r>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (T i p) (c i)<r → ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4:=
    ⟨v,vp,angle.mono fun i a p inn=>a p (d i p ▸ inn)⟩
  have nu:‖n‖=1:=euclideanUnitChartNormal_unit (Q.regular u iu)
  have pre(i:ℕ)(r:ℝ):T i ⁻¹' ball (c i) r=Z i ⁻¹' ball x r:=by
    ext v
    change dist (T i v) (c i)<r ↔ dist (Z i v) x<r
    rw [d]
  have fiber(i:ℕ)(t:ℝ):(c i+t • n∈range (T i)) ↔ (x+t • n∈range (Z i)):=by
    constructor
    · rintro ⟨v,eq⟩
      exact ⟨v,by rw [expr,eq];dsimp only [c];abel⟩
    · rintro ⟨v,eq⟩
      rw [expr] at eq
      exact ⟨v,by rw [sub_eq_iff_eq_add.mp eq];dsimp only [c];abel⟩
  constructor
  · intro conc ε ep k
    have mass(r:ℝ)(rp:0<r):Tendsto (fun i=>s.rescaledPhysicalArea b i (ball (c i) r)) (l:Filter ℕ) (𝓝 ⊤):=by
      apply (conc (ball x r) (ball_mem_nhds x rp)).congr
      intro i
      change _=(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (T i ⁻¹' ball (c i) r)
      rw [pre]
    filter_upwards [raw_regular_concentration_at_moving_centers_gives_infinite_normal_fiber s bp c mass rc N cont one orth n nu ang ε ep k] with i ⟨S,num,hit⟩
    exact ⟨S,num,fun t ht=>⟨(hit t ht).1,(fiber i t).mp (hit t ht).2⟩⟩
  · intro many U near
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp near
    have hits:UnboundedHeightMultiplicity (l:Filter ℕ) (fun i t=>c i+t • n∈range (T i)):=by
      intro ε ep k
      filter_upwards [many ε ep k] with i ⟨S,num,hit⟩
      exact ⟨S,num,fun t ht=>⟨(hit t ht).1,(fiber i t).mpr (hit t ht).2⟩⟩
    have mass:=raw_infinite_normal_fiber_at_moving_centers_gives_regular_area_concentration s bp c rc N cont one orth n nu ang hits r rp
    apply tendsto_nhds_top_mono' mass
    intro i
    change (ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (T i ⁻¹' ball (c i) r)≤_
    rw [pre]
    exact mul_le_mul_of_nonneg_left (measure_mono (preimage_mono sub)) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.actual_area_concentration_iff_unbounded_original_normal_fiber_at_any_curvature_regular_patch_point
