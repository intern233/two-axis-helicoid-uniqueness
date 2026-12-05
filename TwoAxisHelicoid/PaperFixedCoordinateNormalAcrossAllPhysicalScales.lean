import TwoAxisHelicoid.PaperPrescribedCollarLabelsOnTrueFlatLeaves
import TwoAxisHelicoid.PaperSignedCoordinateNormalOfUnitVector
import TwoAxisHelicoid.PaperFullPlaneActuallySampledAtSingularPoints
import TwoAxisHelicoid.PaperDistinctFlatDirectionsSeparateAtFineScale
import TwoAxisHelicoid.PaperPlaneNormalLimitsAtAllPositiveScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- On the given original two-axis surface, a single fixed coordinate
normal is sampled across the entire central plane at every sufficiently
large physical dilation length. It is selected before the scale sequence. -/
theorem fixed_collar_two_axis_surface_has_one_scale_independent_normal
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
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
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let U:=fun m k=>planeNormalSampleEvent X W (e k) (g k) m
  have coverage(m:ℕ)(a:ℕ→ℝ)(pos:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)):∃i k,a i∈U m k:=by
    obtain ⟨φ,P,L,l,mono,_,_,origin,_,finer,blowup,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
    have shrink:=sh.comp mono.tendsto_atTop
    have dim:dimH P≤1:=(raw_blowdown_singular_projection_cover s (a ∘ φ) shrink finer A blowup reg hits outside).1
    obtain ⟨n,un,flat,_⟩:=prescribed_end_collar_angles_have_true_flat_blowdown_planes s hs normal hS j jp d rp rr atlas target cofinal core atR finer shrink A origin blowup reg hits outside
    obtain ⟨k,_,off,_⟩:=two_axis_raw_flat_plane_normal_has_one_nonzero_coordinate s horizontal vertical (a ∘ φ) shrink finer A blowup reg hits outside flat
    have f:IsFlatBlowdownPlane A (e k) 0:=by
      rcases unit_vector_supported_on_one_coordinate un off with eq|eq
      · simpa only [e,←eq] using flat
      · have minus:=flat_plane_neg_normal A flat
        simpa only [eq,neg_neg,neg_zero] using minus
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
#print axioms TwoAxisHelicoid.Paper.fixed_collar_two_axis_surface_has_one_scale_independent_normal
