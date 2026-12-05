import TwoAxisHelicoid.PaperOneActualHolomorphicHeightHasUniformTransverseControlInThePrescribedFullRoundEndCollar
import TwoAxisHelicoid.PaperEveryScalarHolomorphicObservableHasCofinallyBoundedValuesInEachOpenIdealWindow
import TwoAxisHelicoid.PaperTheFullOriginalPhysicalConjugateVectorHasAtMostLinearAmbientGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On the prescribed finite-modulus annulus the full vector of physical
position and its single actual oriented companion is holomorphic. The
real projection escapes uniformly; the entire imaginary projection is
bounded by the same physical radius, in a fixed orientation. -/
theorem the_prescribed_round_original_end_has_one_proper_holomorphic_vector_with_linearly_controlled_imaginary_projection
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
    ∃(F:ℂ→Fin 3→ℂ)(t C:ℝ),t∈Ioc r R ∧ 0<C ∧ AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t} ∧
      (∀z:ℂ,coordinateToEuclidean (fun i=>(F z i).re)=(d.symm z:E3)) ∧
      (∀z:ℂ,r<‖z‖→‖z‖<t→‖coordinateToEuclidean (fun i=>(F z i).im)‖≤C*(1+‖(d.symm z:E3)‖)) ∧
      (∀B:ℝ,∃u∈Ioc r t,∀z:ℂ,r<‖z‖→‖z‖<u→B<‖(d.symm z:E3)‖) ∧
      ∀(P:(Fin 3→ℂ)→ℂ),AnalyticOnNhd ℂ P univ→∀u:ℂ,‖u‖=r→∀V∈𝓝 u,
        ∃B>0,∀v>r,∃z∈V,r<‖z‖ ∧ ‖z‖< min v t ∧ ‖P (F z)‖≤B:=by
  obtain ⟨K,Y,V,ck,vc,vu,vo,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨C,cp,D,_,boundAt⟩:=the_entire_original_end_conjugate_vector_of_a_nonfillable_two_axis_surface_has_at_most_linear_ambient_growth
    s hs normal hS no horizontal vertical ck Y V law
  have cls:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have visits(B:ℝ):∃v>r,∀z:ℂ,r<‖z‖→‖z‖<v→B<‖(d.symm z:E3)‖:=by
    obtain ⟨v,rv,away⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
      (cls.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    exact ⟨v,rv,fun z lo hi=>lt_of_not_ge (fun bad=>away z lo hi (mem_closedBall_zero_iff.mpr bad))⟩
  obtain ⟨b,rb,endK⟩:=cofinal (j '' K) (ck.image j.continuous)
  obtain ⟨b',rb',far⟩:=visits D
  let t:=min b (min b' R)
  have rt:r<t:=lt_min rb (lt_min rb' rr)
  have tR:t≤R:=(min_le_right _ _).trans (min_le_right _ _)
  let A:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen A:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have atarget:A⊆d.target:=by rw [target];exact fun z hz=>⟨hz.1,hz.2.trans_le tR⟩
  have endA(z:ℂ)(hz:z∈A):j.symm (d.symm z)∉K:=by
    intro bad
    exact endK z hz.1 (hz.2.trans_le (min_le_left _ _)) ⟨_,bad,j.apply_symm_apply _⟩
  obtain ⟨σ,sgn,an⟩:=every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
    s hs j jp normal hS d atlas op (complex_open_annulus_isPreconnected rp.le) atarget K Y V vc vu vo law endA
  let q:=j.symm ∘ d.symm
  let F:=fun (z:ℂ)(i:Fin 3)=>(((d.symm z:E3) i:ℝ):ℂ)+I*((σ*Y (q z) i:ℝ):ℂ)
  have analytic:AnalyticOnNhd ℂ F A:=by
    intro z hz
    apply analyticAt_pi_iff.mpr
    intro i
    simpa only [F,q,Function.comp_apply,EuclideanSpace.inner_single_left,map_one,one_mul,ofLp_coord] using an (EuclideanSpace.single i 1) z hz
  have re(z:ℂ):coordinateToEuclidean (fun i=>(F z i).re)=(d.symm z:E3):=by
    have vv:(fun i=>(F z i).re)=WithLp.ofLp (d.symm z:E3):=by funext i;simp [F]
    rw [vv,coord_ofLp]
  have phys(z:ℂ):coordinateToEuclidean (s.position (q z))=(d.symm z:E3):=(jp (q z)).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
  refine ⟨F,t,C,⟨rt,tR⟩,cp,analytic,re,?_,?_,?_⟩
  · intro z lo hi
    have dg:D<‖(d.symm z:E3)‖:=far z lo (hi.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have bound:=boundAt (q z) ((phys z) ▸ dg.le)
    rw [phys] at bound
    have im:(fun i=>(F z i).im)=σ • Y (q z):=by funext i;simp [F]
    rw [im,map_smul,norm_smul]
    rcases sgn with rfl|rfl <;> simpa using bound
  · intro B
    obtain ⟨u,ru,cut⟩:=visits B
    exact ⟨min u t,⟨lt_min ru rt,min_le_right _ _⟩,fun z lo hi=>cut z lo (hi.trans_le (min_le_left _ _))⟩
  · intro P analyticP u hu W nw
    exact every_ideal_window_of_a_finite_annulus_has_cofinally_bounded_holomorphic_scalar_values rp rt
      (fun z hz=>(analyticP _ (mem_univ _)).comp (analytic z hz)) hu nw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_prescribed_round_original_end_has_one_proper_holomorphic_vector_with_linearly_controlled_imaginary_projection
