import TwoAxisHelicoid.PaperLocalCurvatureOnMovingOriginalWindowsUniformlyBoundsTheTrueRiemannianAreaOfEveryConnectedPhysicalComponentMeetingItsSmallerConcentricBall
import TwoAxisHelicoid.PaperPositiveAreaEachPhysicalComponent
import TwoAxisHelicoid.PaperActualAreaConcentrationComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory Manifold
open scoped RealInnerProductSpace Topology ContDiff Manifold ENNReal
/-- In arbitrary recentered regular Euclidean windows the area of each true
component through a concentric near seed is uniformly bounded from both sides. -/
theorem uniform_true_original_component_area_bounds_in_all_smaller_balls_of_an_arbitrary_curvature_regular_translated_dilation_window
    (s:PaperSurface)(q:ℕ→s.carrier){b:ℕ→ℝ}(bp:∀i,0<b i){l:Filter ℕ}{ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(x:E3):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    (∃R>0,∃B:ℝ,∀ᶠ i in l,∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    ∃r>0,∀ρ>0,ρ≤r → ∃B:ℝ≥0∞,B<⊤ ∧ ∀ᶠ i in l,∀v:s.carrier,dist (Z i v) x<ρ →
      let C:=connectedComponentIn (Z i ⁻¹' ball x (2*ρ)) v
      tangentDiskAreaLower ρ≤(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea C ∧
        (ENNReal.ofReal (b i))^2*s.physicalRiemannianArea C≤B := by
  intro Y Z reg
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>x+T i (q i)
  have expr(i:ℕ)(v:s.carrier):Z i v=T i v-T i (q i):=by dsimp only [Z,Y,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier):dist (T i v) (c i)=dist (Z i v) x:=by
    rw [expr,dist_eq_norm,dist_eq_norm];congr 1;dsimp only [c];abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in l,∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=reg
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v ▸ inn)⟩
  obtain ⟨cont,one,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨r,rp,up⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_physical_component_area s bp c rc N cont one orth
  obtain ⟨B,D,_,dp,_,graphs⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s bp c rc N cont one orth
  refine ⟨min r (D/8),lt_min rp (by positivity),?_⟩
  intro ρ pp small
  have r':ρ≤r:=small.trans (min_le_left _ _)
  have d':ρ≤D/8:=small.trans (min_le_right _ _)
  obtain ⟨K,kf,cap⟩:=up ρ pp r'
  refine ⟨K,kf,?_⟩
  filter_upwards [cap,graphs] with i bound get
  intro v near C
  have pc:dist (T i v) (c i)<ρ:=d i v ▸ near
  obtain ⟨G⟩:=get v (pc.trans_le d')
  have pre:T i ⁻¹' ball (c i) (2*ρ)=Z i ⁻¹' ball x (2*ρ):=by ext v;change dist (T i v) (c i)<_ ↔ _;rw [d];rfl
  dsimp only [C]
  rw [←pre]
  exact ⟨physical_component_contains_uniform_positive_area (bp i) G (one v) dp pp (by linarith) pc,bound v pc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_true_original_component_area_bounds_in_all_smaller_balls_of_an_arbitrary_curvature_regular_translated_dilation_window
