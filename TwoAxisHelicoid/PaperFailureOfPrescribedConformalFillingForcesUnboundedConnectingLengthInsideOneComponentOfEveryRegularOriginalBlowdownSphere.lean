import TwoAxisHelicoid.PaperEverySufficientlyHighProperLevelOnAFiniteModulusOriginalCollarHasOneConnectedMaterialContinuumSpanningAntipodalAngles
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff NNReal ENNReal unitInterval

/-- Failure of the prescribed filling produces, on the same connected
component of every late exact sphere, two material points which no path
of bounded normalized length in the given compact regular region joins.
The region may be a shell thicker than that sphere. -/
theorem failure_of_the_prescribed_conformal_filling_forces_unbounded_material_path_diameter_on_one_component_of_each_late_true_sphere
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ}{l:Filter ℕ}(ap:∀i,0<a i)(shr:Tendsto a l (𝓝 0))
    {K:Set E3}(ck:IsCompact K)(off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) (B:ℝ≥0) :
    ∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∃p q:s.carrier,‖Z p‖=1 ∧ ‖Z q‖=1 ∧ q∈connectedComponentIn {w|‖Z w‖=1} p ∧
        ∀γ:C(unitInterval,s.carrier),γ 0=p → γ 1=q → (∀u,Z (γ u)∈K) →
          (B:ℝ≥0∞)<eVariationOn (Z ∘ γ) univ := by
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp (q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q) := rfl
  have cm:IsClosed M := hs ▸ emb.isClosed_range
  obtain ⟨d,r,R,rp,rR,ad,core,target,lim,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  let t := (r+R)/2
  have rt : r<t := by dsimp [t];linarith
  have tr : t<R := by dsimp [t];linarith
  obtain ⟨D,level⟩ := on_a_finite_modulus_collar_each_high_proper_level_has_one_connected_continuum_meeting_opposite_material_rays
    d rp target cofinal (fun y:M=>‖(y:E3)‖) continuous_subtype_val.norm
    (fun H=>by
      convert cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) H) using 1
      ext p
      exact mem_closedBall_zero_iff.symm) rt tr
  have tiny : Tendsto (fun i=>a i*D) l (𝓝 0) := by simpa using shr.mul_const D
  have same := original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle
    s hs j jp normal hS d ad core rp target lim ap shr ck off regular B rp
  filter_upwards [tiny.eventually_lt_const zero_lt_one,same] with i small short
  intro Z
  have si := ap i
  have high : D≤1/a i := (le_div_iff₀ si).mpr (by linarith only [small,mul_comm (a i) D])
  obtain ⟨C,_,conn,physical,⟨p,pc,pr⟩,q,qc,qr⟩ := level _ high
  have left (w:M) (wc:w∈C) : ‖Z (j.symm w)‖=1 := by
    change ‖a i • coordinateToEuclidean (s.position (j.symm w))‖=1
    rw [←jp,j.apply_symm_apply,norm_smul,Real.norm_of_nonneg si.le,(physical _ wc).1]
    exact mul_one_div_cancel si.ne'
  have bridge : j.symm '' C ⊆ {w | ‖Z w‖=1} := by rintro _ ⟨w,wc,rfl⟩;exact left w wc
  have joined := (conn.image _ j.symm.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
    (mem_image_of_mem j.symm pc) bridge
  refine ⟨j.symm p,j.symm q,left _ pc,left _ qc,joined (mem_image_of_mem j.symm qc),?_⟩
  intro γ p0 q1 within
  by_contra! cheap
  have bd := short γ cheap within 0 1
  rw [p0,q1,j.apply_symm_apply,j.apply_symm_apply] at bd
  have rebd : |(d p).re-(d q).re|≤dist (d p) (d q) := by
    rw [Complex.dist_eq]
    exact Complex.abs_re_le_norm (d p-d q)
  linarith only [pr,qr,(le_abs_self _).trans rebd,bd,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_conformal_filling_forces_unbounded_material_path_diameter_on_one_component_of_each_late_true_sphere
