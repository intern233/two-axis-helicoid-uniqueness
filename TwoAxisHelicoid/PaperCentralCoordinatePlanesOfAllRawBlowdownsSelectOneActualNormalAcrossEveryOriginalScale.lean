import TwoAxisHelicoid.PaperPrescribedCollarLabelsOnTrueFlatLeaves
import TwoAxisHelicoid.PaperSignedCoordinateNormalOfUnitVector
import TwoAxisHelicoid.PaperFullPlaneActuallySampledAtSingularPoints
import TwoAxisHelicoid.PaperDistinctFlatDirectionsSeparateAtFineScale
import TwoAxisHelicoid.PaperPlaneNormalLimitsAtAllPositiveScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- If each actual blowdown has some central coordinate plane, its orientation
is automatically the same at all sufficiently small scales in every fixed
finite test of physical positions and material tangent planes. -/
theorem central_coordinate_planes_on_every_original_blowdown_select_a_single_physical_normal_at_all_scales
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (central:∀ {a:ℕ→ℝ} {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop)
    (_shrinks:Tendsto a atTop (𝓝 0)) {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (_blowup: ∀ x ∈ P, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular:∀ x∉P,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (_hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V),
      ∃k:Fin 3,IsFlatBlowdownPlane A (EuclideanSpace.single k 1) 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃k:Fin 3,originalPlaneNormalLimitAtAllScales X (N ∘ X) (EuclideanSpace.single k (1:ℝ)):=by
  intro X
  let W:=N ∘ X
  let e:=fun k:Fin 3=>(EuclideanSpace.single k (1:ℝ):E3)
  have eu(k:Fin 3):‖e k‖=1:=by simp [e]
  have dis(k h:Fin 3)(sg:e k=e h ∨ e k= -(e h)):k=h:=by
    by_contra ne
    rcases sg with eq|eq
    · have val:=congrArg (fun x:E3=>x k) eq
      simp [e,ne] at val
    · have val:=congrArg (fun x:E3=>x k) eq
      simp [e,ne] at val
  choose g hit _nz dense using (fun k=>exists_dense_nonzero_equatorial_grid (eu k))
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let U:=fun m k=>planeNormalSampleEvent X W (e k) (g k) m
  have coverage(m:ℕ)(a:ℕ→ℝ)(pos:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)):∃i k,a i∈U m k:=by
    obtain ⟨φ,P,L,l,mono,_,_,_,_,finer,blowup,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
    have shrink:=sh.comp mono.tendsto_atTop
    have dim:dimH P≤1:=(raw_blowdown_singular_projection_cover s (a ∘ φ) shrink finer A blowup reg hits outside).1
    obtain ⟨k,f⟩:=central finer shrink A blowup reg hits outside
    have data(t:ℕ)(ε:ℝ)(ep:0<ε):∀ᶠ i in (l:Filter ℕ),∃q:s.carrier,
        dist ((a ∘ φ) i • X q) (g k t)<ε ∧ (‖W q-e k‖<ε ∨ ‖W q+e k‖<ε):=
      A.flat_plane_realized_by_original_normals_at_every_point finer reg hits outside W unit orth f dim (hit k t) ep ep
    obtain ⟨i,good⟩:=(planeNormalSampleEvent_eventually_of_pointwise X W (e k) (g k) data m).exists
    exact ⟨φ i,k,good⟩
  obtain ⟨k,all⟩:=one_direction_on_all_scales_for_refining_open_tests U
    (fun m k=>planeNormalSampleEvent_open X W (e k) (g k) m)
    (fun _ _ le k=>planeNormalSampleEvent_refines X W (e k) (g k) le)
    coverage (mutually_nonparallel_plane_grids_on_original_surface_separate s W unit orth e eu dis g dense)
  exact ⟨k,all_resolution_grids_recover_normals_on_original_scales X W (e k) (g k) (dense k) all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.central_coordinate_planes_on_every_original_blowdown_select_a_single_physical_normal_at_all_scales
