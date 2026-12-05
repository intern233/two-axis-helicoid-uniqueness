import TwoAxisHelicoid.PaperMaterialComponentHeightCollapsePassesToRegularBlowdownPatches
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- An actual harmonic patch anchored on a vanishing-height material graph is
locally planar. The common material component is proved by trapping its radial
paths inside the same open projected graph. -/
theorem ActualRegularLimitPatch.an_actual_patch_anchored_on_one_shallow_graph_has_an_affine_subdisk
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{m:E3}{σ:ℝ}
    (Q:ActualRegularLimitPatch s a l L (σ • m))(unit:‖m‖=1)(ap:∀i,0<a i)
    (ψ:ℕ→ℂ→s.carrier)(center:∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=ψ i 0)
    (bars:∀η>0,∀ᶠ i in (l:Filter ℕ),
        let X:=fun p=>a i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 2) ∧ (∀z∈ball (0:ℂ) 2,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) 2,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m):
    ∃d>0,d<1/4096 ∧ ∀z∈ball (0:ℂ) d,inner ℝ (coordinateToEuclidean (Q.position z)) m=σ:=by
  let _ :T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  obtain ⟨pj,pn,contract,_⟩:=concentrationPlaneProjection_properties unit
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨d,_,dp,small,_,segments⟩:=Q.original_radial_subpaths_in_ball (R:=1) zero_lt_one
  refine ⟨d,dp,small,?_⟩
  intro z hz
  have connect:∀ᶠ i in (l:Filter ℕ),Q.parameter i z∈connectedComponentIn ((X i) ⁻¹' ball (σ • m) 1) (Q.parameter i 0):=by
    filter_upwards [segments] with i seg
    let path:=fun t:ℝ=>Q.parameter i (t • z)
    have emb:IsEmbedding (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
    have cont:ContinuousOn path (Icc (0:ℝ) 1):=fun t ht=>(emb.isInducing.continuousAt_iff.mpr (seg z hz t ht).2.1.continuousAt).continuousWithinAt
    have pc:=isPreconnected_Icc.image path cont
    apply pc.subset_connectedComponentIn ⟨0,left_mem_Icc.mpr zero_le_one,by simp only [path,zero_smul]⟩ _ ⟨1,right_mem_Icc.mpr zero_le_one,by simp only [path,one_smul]⟩
    rintro _ ⟨t,ht,rfl⟩;exact (seg z hz t ht).1
  let H:=fun i=>inner ℝ m (X i (Q.parameter i z))
  have ht:Tendsto H (l:Filter ℕ) (𝓝 σ):=by
    apply Metric.tendsto_nhds.mpr
    intro η ep
    filter_upwards [bars η ep,center,connect,segments] with i row ci path seg
    let g:=fun v=>inner ℝ m (X i (ψ i v))
    let U:=ball (0:ℂ) 2
    have identity(v:ℂ)(hv:v∈U):P (X i (ψ i v))=v:=by
      rw [show X i (ψ i v)=J v+g v • m from (row.2.2 v hv).2,map_add,map_smul,show P (J v)=v from pj v,show P m=0 from pn,smul_zero,add_zero]
    have amb(q:s.carrier):let e:=chartAt ℂ q;ContDiffAt ℝ ∞ (X i ∘ e.symm) (e q) ∧ Injective (fderiv ℝ (X i ∘ e.symm) (e q)):=by
      obtain ⟨h,j,_⟩:=scaled_original_surface_smooth_normal_chart s orth (ap i) q
      exact ⟨h,j⟩
    have openImage:IsOpen (ψ i '' U):=by
      apply material_graph_projecting_to_identity_has_open_image amb isOpen_ball row.1 (P:=P) (c:=0)
      · have smooth:ContDiffOn ℝ ∞ g U:=fun v hv=>(row.2.1 v hv).contDiffAt.contDiffWithinAt
        exact (J.contDiff.contDiffOn.add (smooth.smul (contDiffOn_const (c:=m)))).congr (fun v hv=>(row.2.2 v hv).2)
      · intro v hv;rw [sub_zero];exact identity v hv
    have inW:Q.parameter i 0∈(X i) ⁻¹' ball (σ • m) 1:=by
      have h:=(seg z hz 0 (left_mem_Icc.mpr zero_le_one)).1
      change a i • coordinateToEuclidean (s.position (Q.parameter i 0))∈ball (σ • m) 1
      simpa only [zero_smul] using h
    have trapped:=material_parameter_disk_traps_component (ψ i) (show (1:ℝ)<2 by norm_num) row.1 openImage (W:=(X i) ⁻¹' ball (σ • m) 1) (fun v hv hit=>by
      have eq:P (X i (ψ i v)-σ • m)=v:=by rw [map_sub,identity v hv,map_smul,show P m=0 from pn,smul_zero,sub_zero]
      rw [←eq]
      exact (contract _).trans (show ‖X i (ψ i v)-σ • m‖<1 from (dist_eq_norm (X i (ψ i v)) (σ • m) ▸ (mem_ball.mp hit))).le) inW
        (show Q.parameter i 0∈ψ i '' U from ⟨0,mem_ball_self (by norm_num),ci.symm⟩)
    obtain ⟨v,hv,eq⟩:=trapped path
    change dist (inner ℝ m (X i (Q.parameter i z))) σ<η
    rw [←eq,Real.dist_eq];exact (row.2.2 v hv).1
  have cv:Tendsto (fun i=>X i (Q.parameter i z)) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position z))):=by
    simpa only [X,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (ball_subset_ball small.le hz))
  rw [real_inner_comm m (coordinateToEuclidean (Q.position z))]
  exact tendsto_nhds_unique ((continuous_const.inner continuous_id).continuousAt.tendsto.comp cv) ht
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.an_actual_patch_anchored_on_one_shallow_graph_has_an_affine_subdisk
