import TwoAxisHelicoid.PaperTheSignedHeightOfTheWholeActualSemicircularSheetIsBoundedOnOneSide
import TwoAxisHelicoid.PaperFinitelyManyBoundaryComponentsControlAllNodalDomainsOfTheClosedMaterialParameterStrip
import TwoAxisHelicoid.PaperEveryNodalDomainOnTheClosedMaterialStripRestrictsToAtMostOneInteriorDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- Every genuine transverse semicircular sheet with fixed-sign edges
and finitely many inner zeros (or a zero inner arc) has only finitely many
positive domains, both on the closed sheet and its open interior. -/
theorem true_semicircular_material_sheets_have_finitely_many_nodal_domains_if_the_inner_arc_has_finitely_many_zeros
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(habs:∀v,|h v|=|inner ℝ m v|){B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0)→
    Injective G →
    let H:=fun z=>h (X (G z))
    ((∀r,0<H (0,r)) ∨ (∀r,H (0,r)≤0)) → ((∀r,0<H (1,r)) ∨ (∀r,H (1,r)≤0)) →
    (({t:unitInterval|H (t,⟨B,show B≤B from le_rfl⟩)=0}.Finite) ∨ (∀t:unitInterval,H (t,⟨B,show B≤B from le_rfl⟩)≤0)) →
    let O:={x|0<H x}
    ((fun p=>connectedComponentIn O p) '' O).Finite ∧
      ((fun p=>connectedComponentIn (O∩openMaterialPolarStrip B) p) '' (O∩openMaterialPolarStrip B)).Finite:=by
  intro X data inj H left right zeros O
  let clip:=projIcc (0:ℝ) 1 zero_le_one
  let radius:=fun r:ℝ=>(⟨max B r,le_max_left B r⟩:Ici B)
  let g:=fun z:ℝ×ℝ=>G (clip z.2,radius z.1)
  have cr:Continuous radius:=(continuous_const.max continuous_id).subtype_mk _
  have cg:Continuous g:=G.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk (cr.comp continuous_fst))
  have ident(r t:ℝ)(hr:B≤r)(ht:t∈Icc 0 1):g (r,t)=G (⟨t,ht⟩,⟨r,hr⟩):=by
    dsimp only [g,clip,radius]
    rw [projIcc_of_mem zero_le_one ht]
    congr 2
    exact Subtype.ext (max_eq_right hr)
  let y:=Complex.imCLM.comp P
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have pr(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):P (X (g (r,t)))=(r:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I):=by
    rw [ident r t hr ht]
    exact (data ⟨t,ht⟩ ⟨r,hr⟩).1
  have loc(r:ℝ)(hr:B≤r)(t:ℝ)(ht:t∈Icc 0 1):∃U∈𝓝 (g (r,t)),InjOn (P ∘ X) U:=by
    rw [ident r t hr ht]
    exact isometric_complex_horizontal_coordinates_separate_original_points_near_each_transverse_point s N nc unit orth mu P piso _ (data _ _).2.2
  have inside:=a_genuine_semicircular_material_section_contains_a_neighborhood_of_each_interior_point (P ∘ X) (P.continuous.comp cX) g cg bp pr loc

  have strong(T:ℝ)(z:unitInterval×Ici B)(blo:B<(z.2:ℝ))(up:(z.2:ℝ)<T)(a0:0<(z.1:ℝ))(a1:(z.1:ℝ)<1):
      G z∈interior (G '' materialPolarRectangle B T):=by
    have inG:=inside T z.2 ⟨blo,up⟩ z.1 ⟨a0,a1⟩
    rw [ident z.2 z.1 z.2.property z.1.property] at inG
    apply interior_mono _ inG
    rintro _ ⟨⟨r,t⟩,⟨rr,tt⟩,rfl⟩
    exact ⟨(⟨t,tt⟩,⟨r,rr.1⟩),rr.2,(ident r t rr.1 tt).symm⟩
  have linear(z:unitInterval×Ici B):y (X (G z))=(z.2:ℝ)*Real.sin (Real.pi*(z.1:ℝ)):=by
    change (P (X (G z))).im=_
    rw [(data z.1 z.2).1]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]
  have speed(δ:ℝ)(dp:0<δ):∃Q:ℝ,∀r:Ici B,Q≤(r:ℝ) → ∀a b:unitInterval,|H (a,r)-H (b,r)|≤(δ*(r:ℝ))*dist a b:=by
    obtain ⟨Q,qp,bounds⟩:=physical_heights_on_lifted_equatorial_paths_have_arbitrarily_small_lipschitz_slope s N nc unit orth mu tilt (δ/Real.pi) (div_pos dp Real.pi_pos)
    refine ⟨Q,?_⟩
    intro r rb
    have rp:0<(r:ℝ):=qp.trans_le rb
    let arc:C(unitInterval,s.carrier):=⟨fun t=>G (t,r),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have cyl(a:unitInterval):(r:ℝ)/2≤‖fixedNormalProjection m (X (arc a))‖ ∧ ‖fixedNormalProjection m (X (arc a))‖≤2*(r:ℝ) ∧ |inner ℝ m (X (arc a))|≤(r:ℝ):=by
      change (r:ℝ)/2≤‖fixedNormalProjection m (X (G (a,r)))‖ ∧ ‖fixedNormalProjection m (X (G (a,r)))‖≤2*(r:ℝ) ∧ _
      rw [piso,(data a r).1,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact ⟨by linarith,by linarith,(data a r).2.1⟩
    have planar(a b:unitInterval):‖fixedNormalProjection m (X (arc a)-X (arc b))‖≤((r:ℝ)*Real.pi)*dist a b:=by
      change ‖fixedNormalProjection m (X (G (a,r))-X (G (b,r)))‖≤_
      rw [piso,map_sub,(data a r).1,(data b r).1]
      exact the_physical_semicircle_has_lipschitz_parametrization r rp.le a b
    intro a b
    change |h (X (arc a))-h (X (arc b))|≤_
    rw [←map_sub,habs]
    have raw:=bounds r rb arc ((r:ℝ)*Real.pi) cyl planar a b
    rwa [show δ/Real.pi*((r:ℝ)*Real.pi)=δ*(r:ℝ) by field_simp] at raw
  have touch:=every_positive_nodal_component_on_a_true_exterior_half_plane_meets_its_material_boundary s h y bp G inj strong linear speed
  have ch:Continuous H:=h.continuous.comp (cX.comp G.continuous)
  have fin:=finitely_many_positive_material_domains_on_the_closed_exterior_parameter_strip H ch touch left right zeros
  exact ⟨fin,finitely_many_nodal_domains_on_the_closed_material_strip_give_finitely_many_interior_domains (isOpen_lt continuous_const ch) fin⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_semicircular_material_sheets_have_finitely_many_nodal_domains_if_the_inner_arc_has_finitely_many_zeros
