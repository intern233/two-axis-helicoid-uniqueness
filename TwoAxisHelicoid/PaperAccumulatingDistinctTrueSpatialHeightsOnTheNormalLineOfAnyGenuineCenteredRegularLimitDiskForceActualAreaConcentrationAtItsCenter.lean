import TwoAxisHelicoid.PaperOnEveryCurvatureRegularGenuinePossiblyNonflatCenteredLimitDiskTrueRiemannianAreaConcentrationIsExactlyUnboundedOriginalMultiplicityOnTheExactNormalFiber
import TwoAxisHelicoid.PaperAccumulatingLimitFiberMultiplicity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory Manifold
open scoped RealInnerProductSpace Topology ContDiff Manifold ENNReal
/-- Genuine spatial accumulation on the exact normal of a translated material
disk forces infinite true original multiplicity, even when no actual point was
initially chosen exactly on the normal at any of the approximating indices. -/
theorem CenteredOriginalLimitDisk.distinct_true_spatial_heights_accumulating_on_its_normal_force_original_area_concentration
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let x:=coordinateToEuclidean (Q.position u)
    let n:=euclideanUnitChartNormal Q.position u
    let L:={z:E3|∀e>0,∀ᶠ i in (l:Filter ℕ),∃p:s.carrier,dist (Z i p) z<e}
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    (∀e>0,∃t:ℝ,x+t • n∈L ∧ t≠0 ∧ |t|<e) →
    x∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ) := by
  intro Y Z x n L reg crowded
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>x+T i (q i)
  have expr(i:ℕ)(v:s.carrier):Z i v=T i v-T i (q i):=by dsimp only [Z,Y,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier)(y:E3):dist (T i v) (y+T i (q i))=dist (Z i v) y:=by
    rw [expr,dist_eq_norm,dist_eq_norm];congr 1;abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=reg
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v x ▸ inn)⟩
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨nc,one,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨B,D,Bp,dp,small,disks⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s bp c rc N nc one orth
  obtain ⟨v,vp,angles⟩:=Q.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound finer bp normal iu reg (1/4) (by norm_num)
  let r:=min (D/24) (v/3)
  have rp:0<r:=lt_min (by positivity) (by positivity)
  have un:‖n‖=1:=euclideanUnitChartNormal_unit (Q.regular u iu)
  apply (Q.actual_area_concentration_iff_unbounded_original_normal_fiber_at_any_curvature_regular_patch_point finer bp normal iu reg).mpr
  apply unbounded_material_multiplicity_from_accumulating_limit_heights (l:Filter ℕ) _ {t:ℝ|x+t • n∈L} rp crowded
  intro t lim ht η ηp
  let y:=x+t • n
  let ρ:=min (η/4) r
  have ρp:0<ρ:=lt_min (by positivity) rp
  have rd:r≤D/24:=min_le_left _ _
  have rv:r≤v/3:=min_le_right _ _
  have ρr:ρ≤r:=min_le_right _ _
  have ρη:ρ≤η/4:=min_le_left _ _
  have disty:dist y x=|t|:=by simp only [y,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
  have hits:y∈L:=lim
  filter_upwards [disks,angles,hits ρ ρp] with i gs tilt ⟨p,pc⟩
  have near:=dist_triangle (Z i p) y x
  rw [disty] at near
  obtain ⟨G⟩:=gs p (by change dist (T i p) (x+T i (q i))<D/8;rw [d];linarith)
  have σ:∃α:ℝ,(α=1 ∨ α= -1) ∧ ‖n-α • N p‖≤1/4:=by
    rcases tilt p (by change dist (Z i p) x<v;linarith) with plus|minus
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev n (N p)] using plus.le⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N p)] using minus.le⟩
  obtain ⟨w,_,h,bd,hit⟩:=tangent_graph_component_meets_fixed_normal_line (bp i) G (one p) Bp small un σ orth ρp (by linarith) (d i p y ▸ pc)
  refine ⟨t+h,by simpa only [add_sub_cancel_left] using (bd.trans_le (by linarith):|h|<η),w,?_⟩
  change T i w=(y+T i (q i))+h • n at hit
  change Z i w=x+(t+h) • n
  rw [expr,hit,add_smul]
  dsimp only [y];abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.distinct_true_spatial_heights_accumulating_on_its_normal_force_original_area_concentration
