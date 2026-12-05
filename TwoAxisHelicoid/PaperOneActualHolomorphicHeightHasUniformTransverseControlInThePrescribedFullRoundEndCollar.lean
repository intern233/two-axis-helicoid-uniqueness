import TwoAxisHelicoid.PaperEveryPrescribedConnectedOriginalEndChartRealizesOneOrientedPhysicalCompanion
import TwoAxisHelicoid.PaperAllOriginalTransverseComplexHeightWindowsActuallyFlattenInOneTrueDirection
import TwoAxisHelicoid.AnnularEndInverseEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In the prescribed finite-modulus parameter, the *same* actual complex
height is holomorphic on a full annulus. Its imaginary part is uniformly
sublinear in physical distance as the ideal circle is approached, and
the original curvature and normal flatten uniformly on its transverse
value windows. None of the estimates is restricted to radial paths. -/
theorem in_the_given_finite_collar_one_holomorphic_height_has_uniform_transverse_control_along_the_whole_ideal_circle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(H:ℂ→ℂ)(t:ℝ),(m=e1 ∨ m=e3) ∧ t∈Ioc r R ∧
      AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t} ∧
      (∀z:ℂ,(H z).re=inner ℝ m (d.symm z:E3)) ∧
      ∀C:ℝ,∀ε>0,∃u∈Ioc r t,∀z:ℂ,r<‖z‖→‖z‖<u→
        |(H z).im|<ε*‖(d.symm z:E3)‖ ∧ (|(H z).re|≤C*(1+|(H z).im|)→
          ‖(d.symm z:E3)‖*surfaceCurvatureScale s.position (j.symm (d.symm z))<ε ∧
          (‖N (d.symm z:E3)-m‖<ε ∨ ‖N (d.symm z:E3)+m‖<ε)):=by
  obtain ⟨m,axis,_,windows⟩:=all_transverse_complex_height_windows_of_the_nonfillable_surface_flatten s hs normal hS no horizontal vertical
  obtain ⟨K,Y,V,ck,vc,vu,vo,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨sub,flat⟩:=windows K Y V ck vc vu vo law
  obtain ⟨b,rb,endK⟩:=cofinal (j '' K) (ck.image j.continuous)
  let t:=min b R
  have rt:r<t:=lt_min rb rr
  let A:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen A:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have atarget:A⊆d.target:=by rw [target];exact fun z hz=>⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
  have endA(z:ℂ)(hz:z∈A):j.symm (d.symm z)∉K:=by
    intro bad
    exact endK z hz.1 (hz.2.trans_le (min_le_left _ _)) ⟨_,bad,j.apply_symm_apply _⟩
  obtain ⟨σ,sgn,an⟩:=every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
    s hs j jp normal hS d atlas op (complex_open_annulus_isPreconnected rp.le) atarget K Y V vc vu vo law endA
  let W:=fun z:ℂ=>inner ℝ m (coordinateToEuclidean (Y (j.symm (d.symm z))))
  let H:=fun z:ℂ=>((inner ℝ m (d.symm z:E3):ℝ):ℂ)+I*((σ*W z:ℝ):ℂ)
  have re(z:ℂ):(H z).re=inner ℝ m (d.symm z:E3):=by simp [H]
  have im(z:ℂ):|(H z).im|=|W z|:=by rcases sgn with rfl|rfl <;> simp [H]
  refine ⟨m,H,t,axis,⟨rt,min_le_right _ _⟩,an m,re,?_⟩
  intro C ε ep
  obtain ⟨D,_,subD⟩:=sub ε ep
  obtain ⟨B,_,flatB⟩:=flat C ε ep
  have cls:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨h,rh,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) (max D B))
    (cls.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  refine ⟨min h t,⟨lt_min rh rt,min_le_right _ _⟩,?_⟩
  intro z low close
  let p:=j.symm (d.symm z)
  have phys:coordinateToEuclidean (s.position p)=(d.symm z:E3):=(jp p).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  have big:max D B<‖(d.symm z:E3)‖:=lt_of_not_ge (fun small=>far z low (close.trans_le (min_le_left _ _)) (mem_closedBall_zero_iff.mpr small))
  have largeD:D≤‖coordinateToEuclidean (s.position p)‖:=phys ▸ (le_max_left _ _).trans big.le
  have largeB:B≤‖coordinateToEuclidean (s.position p)‖:=phys ▸ (le_max_right _ _).trans big.le
  refine ⟨?_,?_⟩
  · rw [im]
    simpa only [Function.comp_apply,phys] using subD p largeD
  · intro win
    rw [re,im] at win
    have er:inner ℝ (coordinateToEuclidean (s.position p)) m=inner ℝ m (d.symm z:E3):=by rw [phys,real_inner_comm]
    have values:=flatB p largeB (by change |inner ℝ (coordinateToEuclidean (s.position p)) m|≤_;rwa [er])
    simpa only [Function.comp_apply,phys] using values
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_the_given_finite_collar_one_holomorphic_height_has_uniform_transverse_control_along_the_whole_ideal_circle
