import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
/-- The fiber is the true normal of the supplied immersed parameter. Neither
a chosen orientation of the disk germs nor a fixed observation center is needed. -/
theorem RegularCenteredMaterialTrack.true_area_concentration_gives_unbounded_material_multiplicity_on_the_exact_normal_of_the_immersed_parameter
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    {z:ℂ}(iz:z∈Ω)(sf:ContDiffAt ℝ ∞ F z)(inj:Injective (fderiv ℝ F z)):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let x:=coordinateToEuclidean (F z)
    let n:=euclideanUnitChartNormal F z
    x∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ) →
      UnboundedHeightMultiplicity (l:Filter ℕ) (fun i t=>x+t • n∈range (Z i)) := by
  intro Y Z x n conc
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>x+T i (q i)
  have expr(i:ℕ)(v:s.carrier): Z i v=T i v-T i (q i):=by dsimp only [Z,Y,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier):dist (T i v) (c i)=dist (Z i v) x:=by
    rw [expr,dist_eq_norm,dist_eq_norm];congr 1;dsimp only [c];abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=track.curvature z iz
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v ▸ inn)⟩
  obtain ⟨cont,one,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨v,vp,angle⟩:=track.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal finer bp normal iz sf inj (1/4) (by norm_num)
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  have ang:∃r>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (T i p) (c i)<r → ‖N p-n‖<1/4 ∨ ‖N p+n‖<1/4:=
    ⟨v,vp,angle.mono fun i a p inn=>min_lt_iff.mp (a p (d i p ▸ inn))⟩
  have pre(i:ℕ)(r:ℝ):T i ⁻¹' ball (c i) r=Z i ⁻¹' ball x r:=by ext v;change dist (T i v) (c i)<r ↔ dist (Z i v) x<r;rw [d]
  have mass(r:ℝ)(rp:0<r):Tendsto (fun i=>s.rescaledPhysicalArea b i (ball (c i) r)) (l:Filter ℕ) (𝓝 ⊤):=by
    apply (conc (ball x r) (ball_mem_nhds x rp)).congr
    intro i
    change _=(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (T i ⁻¹' ball (c i) r)
    rw [pre]
  intro ε ep k
  filter_upwards [raw_regular_concentration_at_moving_centers_gives_infinite_normal_fiber s bp c mass rc N cont one orth n (euclideanUnitChartNormal_unit inj) ang ε ep k] with i ⟨S,num,hit⟩
  refine ⟨S,num,?_⟩
  intro t ht
  obtain ⟨hs,p,eq⟩:=hit t ht
  change T i p=c i+t • n at eq
  exact ⟨hs,p,by rw [expr,eq];dsimp only [c];abel⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.true_area_concentration_gives_unbounded_material_multiplicity_on_the_exact_normal_of_the_immersed_parameter
