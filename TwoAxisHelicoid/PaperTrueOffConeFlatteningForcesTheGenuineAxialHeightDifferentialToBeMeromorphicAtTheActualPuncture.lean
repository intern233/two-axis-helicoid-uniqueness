import TwoAxisHelicoid.PaperAllDistantActualHeightZeroPointsIncludingBothStraightSeamsHaveAFiniteOpenSignedNodalCover
import TwoAxisHelicoid.PaperAFiniteOpenSignedMaterialCoverOfAllDistantZeroSamplesForcesMeromorphicityOfTheActualPunctureHeight
import TwoAxisHelicoid.PaperRawAnnularHorizontalData
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff unitInterval

/-- Off-axis flattening about a true coordinate axis makes the true
holomorphic physical height and its Weierstrass height differential
meromorphic in every specified actual holomorphic puncture chart. -/
theorem off_axis_flattening_about_a_true_axis_forces_its_genuine_height_and_differential_to_be_meromorphic_in_the_original_puncture
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)(k:Fin 3)(coord:∀v:E3,inner ℝ m v=v k)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε):
    letI:=S
    ∀(E:PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z k) 0 ∧
      ∃F:ℂ→ℂ,MeromorphicAt F 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=(E.coord.symm z:E3) k ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z:=by
  let _:=S
  intro E he Y
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(p:s.carrier):(j p:E3)=X p:=rfl
  have normal':IsGeometricUnitNormalField s.image N:=by rwa [hs]
  obtain ⟨A,_,make⟩:=the_entire_distant_zero_plane_including_both_true_axis_rays_has_a_finite_open_material_polar_cover s normal' horizontal vertical axis mu tilt
  obtain ⟨_,_,_,_,P,data⟩:=raw_annular_horizontal_chart_data ⟨s,hs⟩ normal hS E he
  let F:=P k
  obtain ⟨r,rp,localData⟩:=Metric.mem_nhdsWithin_iff.mp (data k)
  let t:=min r E.radius
  have tp:0<t:=lt_min rp E.radius_pos
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  let h:=fun p:M=>(p:E3) k
  have germ(z:ℂ)(hz:z∈Ω):(F z).re=h (E.coord.symm z) ∧ HasDerivAt F (immersionComplexCoefficient Y z k) z:=
    localData (show z∈ball (0:ℂ) r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_left _ _)),norm_pos_iff.mp hz.1⟩)
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have an:AnalyticOnNhd ℂ F Ω:=fun z hz=>DifferentiableOn.analyticAt
    (fun w hw=>(germ w hw).2.differentiableAt.differentiableWithinAt) (op.mem_nhds hz)
  have target:E.coord.target={z:ℂ|0<‖z‖ ∧ ‖z‖<E.radius}:=by
    rw [E.target_eq];ext z
    change (z∈ball (0:ℂ) E.radius ∧ z≠0) ↔ 0<‖z‖ ∧ ‖z‖<E.radius
    rw [mem_ball_zero_iff,norm_pos_iff,and_comm]
  have toR:Tendsto (fun p:M=>‖E.coord p‖) (cocompact M) (𝓝 (0:ℝ)):=by simpa only [norm_zero,Function.comp_def] using (continuous_norm.continuousAt.tendsto.comp E.to_zero)
  obtain ⟨W,_,loc⟩:=all_material_points_at_large_projected_radius_lie_in_each_prescribed_original_end_collar E.coord E.compact_core target toR (fixedNormalProjection m) tp
  let B:=max A W
  obtain ⟨n,G,inj,rad,finite,cov⟩:=make B (le_max_left _ _)
  let J:=(Bool×Fin n)⊕Bool
  let g:=fun i:J=>(⟨j ∘ G i,j.continuous.comp (G i).continuous⟩:C(unitInterval×Ici B,M))
  have closedM:IsClosed M:=hs ▸ emb.isClosed_range
  have mer:MeromorphicAt F 0:=by
    apply a_full_far_zero_level_cover_by_genuine_finite_nodal_material_charts_forces_a_meromorphic_filled_height closedM E F h tp (min_le_right _ _) an (fun z p n=>(germ z ⟨p,n⟩).1) g
    · exact fun i y hy z hz eq=>inj i hy hz (j.injective eq)
    · intro i w hw
      apply loc
      change W≤‖fixedNormalProjection m (j (G i w):E3)‖
      rw [jp]
      exact (le_max_right A W).trans (w.2.property.trans (rad i w hw))
    · intro i
      have eq(w:unitInterval×Ici B):h (g i w)=inner ℝ m (X (G i w)):= (coord _).symm
      simpa only [eq] using finite i
    · intro p far zero
      let q:=j.symm p
      have xq:X q=(p:E3):=(jp q).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
      obtain ⟨i,w,win,eq⟩:=cov q (by rwa [←xq] at far) (by change inner ℝ m (X q)=0;rw [xq,coord];exact zero)
      exact ⟨i,w,win,(congrArg j eq).trans (j.apply_symm_apply _)⟩
  exact ⟨mer.deriv.congr ((data k).mono fun _ z=>z.2.deriv),F,mer,data k⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.off_axis_flattening_about_a_true_axis_forces_its_genuine_height_and_differential_to_be_meromorphic_in_the_original_puncture
