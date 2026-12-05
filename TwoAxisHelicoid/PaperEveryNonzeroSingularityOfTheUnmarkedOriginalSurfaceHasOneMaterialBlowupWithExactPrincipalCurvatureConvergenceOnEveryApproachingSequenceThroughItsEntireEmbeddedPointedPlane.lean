import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceApproachingTheEmbeddedPointedPlaneHasPrincipalCurvatureConvergingToTheTruePrincipalCurvatureAtItsSpatialLimit
import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceAtANonzeroCurvatureSingularityHasOnePointedBlowupWithUniformStrongLocalChordArcBoundsOnAllMaterialPairsInEveryFixedSpatialWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- From every nonzero original singularity, and near any prescribed material marks
tending to it, the same chosen blowup has exact principal curvature convergence on
every approaching sequence in its entire pointed embedded plane. Its actual limiting
charts have curvature one at the center and at most two everywhere. -/
theorem every_nonzero_unmarked_original_singularity_has_a_single_pointed_blowup_with_exact_material_principal_curvature_convergence_on_the_entire_embedded_plane
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      Tendsto (fun j=>b j/a (ι j)) atTop atTop ∧
      let Z:=fun j (w:s.carrier)=>b j • (X w-X (q j))
      let κ:=fun j=>surfaceCurvatureScale (fun w=>b j • s.position w)
      (∀j,0<b j ∧ κ j (q j)=1) ∧
      (∀T>0,∃δ>0,∀ᶠ j in atTop,∀w v:s.carrier,‖Z j w‖<T → ‖Z j v‖<T → dist (Z j v) (Z j w)<δ →
        HasShortPhysicalPath (Z j) w v (80*dist (Z j v) (Z j w))) ∧
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃(F:ℂ→E3)(A:CenteredOriginalPlaneCharts s q b l F),
        Topology.IsClosedEmbedding F ∧ range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        chartCurvatureScale (A.disk 0).position 0=1 ∧
        ∀u:ℂ,chartCurvatureScale (A.disk u).position 0≤2 ∧
          ∀t:ℕ→s.carrier,Tendsto (fun j=>Z j (t j)) (l:Filter ℕ) (𝓝 (F u)) →
            Tendsto (fun j=>κ j (t j)) (l:Filter ℕ) (𝓝 (chartCurvatureScale (A.disk u).position 0)):=by
  intro X
  obtain ⟨ι,q,b,co,cz,short,grow,unit,bounded,paths,plane⟩:=every_original_material_sequence_at_any_nonzero_curvature_singularity_has_a_single_pointed_blowup_with_uniform_small_chord_paths_for_every_original_pair_in_every_fixed_spatial_window s ap shr z nz sing p hit
  refine ⟨ι,q,b,co,cz,short,grow,?_⟩
  intro Z κ
  have bp(j:ℕ):0<b j:=(unit j).1
  have eq(j:ℕ)(w:s.carrier):κ j w=surfaceCurvatureScale (fun v=>b j • (s.position v-s.position (q j))) w:=by
    have zero:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp j) 0 w
    simp only [sub_zero] at zero
    exact zero.trans (positive_surface_dilation_curvature s.regular_charts s.minimal (bp j) (s.position (q j)) w).symm
  have one(j:ℕ):κ j (q j)=1:=(eq j _).trans (unit j).2
  refine ⟨fun j=>⟨bp j,one j⟩,paths,?_⟩
  intro l finer
  obtain ⟨F,⟨A⟩,embedding,trace,center,lim,_⟩:=plane l finer
  have bound(R:ℝ)(rp:0<R):∀ᶠ j in (l:Filter ℕ),∀w:s.carrier,‖Z j w‖<R→κ j w≤2:=
    ((bounded R rp).filter_mono finer).mono fun j h w hw=>(eq j w).symm ▸ h w hw
  have cv:=A.principal_curvature_of_every_approaching_original_material_sequence_converges_to_the_actual_curvature_of_the_same_pointed_plane bp embedding.isEmbedding trace bound
  have at0:Tendsto (fun j=>Z j (q j)) (l:Filter ℕ) (𝓝 (F 0)):=by
    rw [center];simpa only [Z,sub_self,smul_zero] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:E3)) (l:Filter ℕ) (𝓝 0))
  refine ⟨F,A,embedding,trace,center,lim,tendsto_nhds_unique (cv 0 q at0) (tendsto_const_nhds.congr' (Eventually.of_forall fun j=>(one j).symm)),?_⟩
  intro u
  refine ⟨?_,cv u⟩
  let v:=fun j=>framedExpMap s.physicalInducedMetric (q j) ((b j)⁻¹ • u)
  have near:Tendsto (fun j=>Z j (v j)) (l:Filter ℕ) (𝓝 (F u)):=(lim.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ u)
  apply le_of_tendsto (cv u v near)
  filter_upwards [bound (‖F u‖+1) (by positivity),near.norm.eventually_lt_const (by linarith:‖F u‖<‖F u‖+1)] with j h hj
  exact h _ hj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_unmarked_original_singularity_has_a_single_pointed_blowup_with_exact_material_principal_curvature_convergence_on_the_entire_embedded_plane

