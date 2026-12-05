import TwoAxisHelicoid.PaperEveryOriginalMaterialMarkSufficientlyNearACompactCentralPolarRectangleOfAnyUnmarkedBlowdownLiesOnAGenuineOrderedEmbeddedOriginalSpiralAtItsPrescribedPolarParameter
import TwoAxisHelicoid.PaperAPlanePhysicallySampledAtEveryFarOriginalScaleSuppliesGenuineEmbeddedOrderedMultiturnSpiralsInThatExactSameFixedPlaneAtEveryFarScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

def HasOrderedCentralOriginalSpiralThrough (s:PaperSurface)(N:E3→E3)(a lo hi B ε:ℝ)(m:E3)(unit:‖m‖=1)(v:ℝ×ℝ)(p:s.carrier):Prop:=
  let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
  let D:=Icc lo hi ×ˢ Icc 0 B
  let E:=Icc lo hi ×ˢ Icc 0 (B-1)
  let Y:=fun z:ℝ×ℝ=>concentrationPlaneInclusion unit (z.1 • orientationRay (z.2:OrientationCircle))
  ∃δ>0,∃G:ℝ×ℝ→s.carrier,
    let H:=fun z=>inner ℝ (X (G z)) m
    G v=p ∧ IsEmbedding (fun z:D=>G z.val) ∧
      (∀z∈D,|H z|< min δ ε ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ X (G z)=Y z+H z • m) ∧
      ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) ∧
      ∀z∈D,∀p:s.carrier,dist (X p) (Y z)<δ → surfaceCurvatureScale s.position p<ε*a ∧
        (‖N (coordinateToEuclidean (s.position p))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+m‖<ε)

/-- Both thresholds are uniform in the actual material mark, its radius and its
phase. The indicated graph is an embedding into the original surface. -/
theorem every_sufficiently_low_original_material_mark_over_a_far_fixed_polar_rectangle_lies_at_its_prescribed_parameter_of_a_strictly_ordered_embedded_spiral
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){n:E3}(unit:‖n‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n)
    {lo hi B ε:ℝ}(lp:0<lo)(base:1∈Icc lo hi)(turn:1≤B)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection unit
    let D:=Icc lo hi ×ˢ Icc 0 B
    ∃d>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀(v:D)(p:s.carrier),
      |inner ℝ (a • X p) n|<d → P (a • X p)=v.val.1 • orientationRay (v.val.2:OrientationCircle) →
        HasOrderedCentralOriginalSpiralThrough s N a lo hi B ε n unit v.val p:=by
  classical
  intro X P D
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ unit fixed
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have positive(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a bound v p low foot miss using fun i:ℕ=>bad (e i) (positive i) (e i) (positive i)
  have tiny:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(bound i).1.le) (fun i=>(bound i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,inc,⟨L⟩⟩:=exists_raw_end_limit_on_subsequence s a (fun i=>(bound i).1) tiny
  have flat:=L.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice tendsto_const_nhds
  obtain ⟨δ,δp,d,dp,event⟩:=L.every_original_material_mark_sufficiently_near_a_true_central_polar_rectangle_lies_on_an_ordered_embedded_spiral_at_its_exact_prescribed_radial_and_angular_parameter normal flat lp base turn ep
  have lim:Tendsto (e ∘ f) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  obtain ⟨i,go,ei⟩:=(event.and (L.finer (lim.eventually (gt_mem_nhds dp)))).exists
  let u:=v (f i)
  let q:=p (f i)
  let x:=a (f i) • X q
  let h:=inner ℝ x n
  have geq:concentrationPlaneInclusion unit (P x)+h • n=x:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane n).orthogonalProjectionOnto x)):normalReferencePlane n):E3)+h • n=x
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply]
    change x-h • n+h • n=x
    abel
  have xy:concentrationPlaneInclusion unit (u.val.1 • orientationRay (u.val.2:OrientationCircle))+h • n=x:=by rw [←show P x=u.val.1 • orientationRay (u.val.2:OrientationCircle) from foot (f i)];exact geq
  obtain ⟨G,mark,emb,geom,order,ball⟩:=go u q h ((low (f i)).trans ei) xy.symm
  exact miss (f i) ⟨δ,δp,G,mark,emb,geom,order,ball⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_low_original_material_mark_over_a_far_fixed_polar_rectangle_lies_at_its_prescribed_parameter_of_a_strictly_ordered_embedded_spiral
