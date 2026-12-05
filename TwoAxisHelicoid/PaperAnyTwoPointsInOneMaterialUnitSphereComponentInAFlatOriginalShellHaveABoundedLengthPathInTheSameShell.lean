import TwoAxisHelicoid.PaperEveryComponentOfATransverseOriginalCylinderAvoidingItsLidsIsOneGlobalMaterialGraph
import TwoAxisHelicoid.PaperAnyTwoPointsInTheClosedUnitPlanarAnnulusHaveAShortUniformlyLipschitzPolarPath
import TwoAxisHelicoid.PaperFiniteVariationOfDifferentiablePhysicalArcs
import TwoAxisHelicoid.AnnularEndInverseEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal ENNReal RealInnerProductSpace unitInterval
/-- A single annulus of original material suffices. When the normals are
transverse and the material lies near the equatorial plane in that shell,
every two points of one unit-sphere component have a uniformly short
original path in the fixed punctured shell. -/
theorem each_material_unit_sphere_component_in_one_transverse_flat_shell_has_uniformly_bounded_physical_diameter
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {scale:ℝ}(sp:0<scale){n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p=>scale • X p
    (∀p:s.carrier,1/2≤‖Y p‖→‖Y p‖≤2→|inner ℝ (Y p) n|<1/8 ∧ 1/2< |inner ℝ n (N (X p))|)→
    ∀p:s.carrier,‖Y p‖=1→∀q∈connectedComponentIn {w:s.carrier|‖Y w‖=1} p,
      ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ γ 1=q ∧ (∀t,1/2≤‖Y (γ t)‖ ∧ ‖Y (γ t)‖≤2) ∧
        eVariationOn (Y ∘ γ) univ≤(40:ℝ≥0∞):=by
  intro X Y flat
  let P:=concentrationPlaneProjection un
  let G:=P ∘ Y
  let H:=fun p=>inner ℝ (Y p) n
  let Ω: Set ℂ:={z|1/2<‖z‖ ∧ ‖z‖<3/2}
  let U: Set s.carrier:={p|G p∈Ω ∧ |H p|<1/4}
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have cy:Continuous Y:=(continuous_const_smul scale).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have cg:Continuous G:=P.continuous.comp cy
  have ch:Continuous H:=cy.inner continuous_const
  have ou:IsOpen U:=(op.preimage cg).inter (isOpen_lt ch.abs continuous_const)
  have le(q):‖G q‖≤‖Y q‖:=(concentrationPlaneProjection_properties un).2.2.1 _
  have upper(q):‖Y q‖≤‖G q‖+|H q|:=by
    let J:=concentrationPlaneInclusion un
    have e:J (G q)=Y q-H q • n:=by
      change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm
        ((normalReferencePlane n).orthogonalProjectionOnto (Y q))):normalReferencePlane n):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply]
      rfl
    calc ‖Y q‖ = ‖J (G q)+H q • n‖ :=by rw [e,sub_add_cancel]
         _ ≤ ‖J (G q)‖+‖H q • n‖:=norm_add_le _ _
         _ = _:=by rw [norm_smul,Real.norm_eq_abs,un,mul_one,(concentrationPlaneProjection_properties un).2.2.2]
  have inShell(q:s.carrier)(z:G q∈Ω)(small:|H q|≤1/4):1/2≤‖Y q‖ ∧ ‖Y q‖≤2:=by
    obtain ⟨lo,hi⟩:=z
    exact ⟨lo.le.trans (le q),by linarith only [hi,upper q,small]⟩
  have lids(q:s.carrier)(hq:G q∈Ω):|H q|≠1/4:=by
    intro h
    obtain ⟨lo,hi⟩:=inShell q hq h.le
    have small:= (flat q lo hi).1
    change |H q|<1/8 at small
    linarith
  have dot(q:s.carrier)(hq:q∈U):1/2≤ |inner ℝ n (N (X q))|:=by
    obtain ⟨lo,hi⟩:=inShell q hq.1 hq.2.le
    exact (flat q lo hi).2.le
  have ring(q:s.carrier)(eq:‖Y q‖=1):3/4≤‖G q‖ ∧ ‖G q‖≤1 ∧ q∈U:=by
    obtain ⟨small,_⟩:=flat q (by rw [eq];norm_num) (by rw [eq];norm_num)
    change |H q|<1/8 at small
    have low:3/4≤‖G q‖:=by linarith only [upper q,eq,small]
    have hi:‖G q‖≤1:=(le q).trans_eq eq
    exact ⟨low,hi,⟨by linarith,by linarith⟩,by linarith⟩
  intro p hp q hq
  have hqu:‖Y q‖=1:=connectedComponentIn_subset {w:s.carrier|‖Y w‖=1} p hq
  have pu:= (ring p hp).2.2
  have qu: q∈connectedComponentIn U p:=connectedComponentIn_mono p (fun _ hw=>(ring _ hw).2.2) hq
  obtain ⟨g,sec,back⟩:=each_transverse_material_component_between_two_empty_lids_is_one_global_section s normal sp un op
    (complex_open_annulus_isPreconnected (by norm_num)) (δ:=1/2) (by norm_num) lids dot p pu
  obtain ⟨β,start,stop,rs,bl⟩:=two_points_in_a_closed_unit_planar_annulus_are_joined_at_uniform_bounded_speed
    (d:=3/4) (by norm_num) (ring p hp).1 (ring p hp).2.1 (ring q hqu).1 (ring q hqu).2.1
  have base(t:unitInterval):β t∈Ω:=⟨by linarith [(rs t).1],by linarith [(rs t).2]⟩
  let β':C(unitInterval,Ω):=⟨fun t=>⟨β t,base t⟩,β.continuous.subtype_mk _⟩
  let γ:=g.comp β'
  have project(t:unitInterval):G (γ t)=β t:=(sec (β' t)).1
  have inside(t:unitInterval):γ t∈U:=connectedComponentIn_subset _ _ (sec (β' t)).2
  have u0:β' 0=⟨G p,pu.1⟩:=Subtype.ext start
  have u1:β' 1=⟨G q,(ring q hqu).2.2.1⟩:=Subtype.ext stop
  refine ⟨γ,(congrArg g u0).trans (back p (mem_connectedComponentIn pu) _),
    (congrArg g u1).trans (back q qu _),fun t=>inShell _ (inside t).1 (inside t).2.le,?_⟩
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have near(t:unitInterval):∀ᶠ u in 𝓝 t,dist (Y (γ u)) (Y (γ t))≤40*dist u t:=by
    let q:=γ t
    have charts:=scaled_original_surface_smooth_normal_chart s orth sp q
    obtain ⟨r,rp,D,agree⟩:=(transverse_physical_chart_has_bounded_inverse Y P (chartAt ℂ q) (mem_chart_source ℂ q) ou
      (inside t) (C:=1+1/(1/2:ℝ)) (by norm_num) (charts.1.of_le (by simp)) charts.2.1
      (fun v=>uniform_transverse_tangent_projection_bound un (unit q) (δ:=1/2) (by norm_num) (dot q (inside t)) _ (charts.2.2 v))).2
    have nb:∀ᶠ u in 𝓝 t,G (γ u)∈ball (G q) r:=((cg.comp γ.continuous).tendsto t).eventually (ball_mem_nhds _ rp)
    filter_upwards [γ.continuous.continuousAt.eventually agree,nb] with u eq hu
    have bound:=D.speed (G (γ u)) hu (G q) (mem_ball_self rp)
    change D.sectionMap (G (γ u))=γ u at eq
    rw [eq,D.center] at bound
    change dist (Y (γ u)) (Y (γ t))≤_ at bound
    change dist (Y (γ u)) (Y (γ t))≤(1+1/(1/2:ℝ)+1)*dist (G (γ u)) (G (γ t)) at bound
    rw [project,project] at bound
    have speed:=bl.dist_le_mul u t
    norm_num at bound speed
    linarith
  have lip:LipschitzWith 40 (Y ∘ γ):=LipschitzWith.of_dist_le_mul (unit_interval_centered_speed_bounds_control_every_pair (Y ∘ γ) near)
  let j:unitInterval→ℝ:=Subtype.val
  have mono:Monotone j:=fun _ _ h=>h
  have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun t=>⟨t.2.1,t.2.2⟩
  have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
    change eVariationOn j univ=1
    have e:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
    simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using e
  have result:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
  simpa only [comp_id,variation,mul_one,ENNReal.coe_ofNat] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_material_unit_sphere_component_in_one_transverse_flat_shell_has_uniformly_bounded_physical_diameter
