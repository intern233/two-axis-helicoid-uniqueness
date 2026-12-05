import TwoAxisHelicoid.PaperTranslatedSpatialLogIsRealAnalyticOffItsPole
import TwoAxisHelicoid.PaperExteriorCKMRPotentialOnTheEntireActualFiniteAxialSlab
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix Laplacian
open scoped Topology RealInnerProductSpace ContDiff

/-- Logarithmic distance on a harmonic conformal Euclidean disk is real
analytic and subharmonic away from its chosen spatial pole. -/
theorem a_translated_logarithmic_radius_is_analytic_subharmonic_on_every_physical_conformal_disk
    {Z:ℂ→E3}{z:ℂ}(hm:HarmonicAt Z z)
    (iso:inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (p:E3)(away:Z z≠p):
    AnalyticAt ℝ (fun w=>Real.log ‖Z w-p‖) z ∧ 0≤(Δ (fun w=>Real.log ‖Z w-p‖)) z:=by
  let X:=fun w=>Z w-p
  have hh:HarmonicAt X z:=hm.sub (harmonicAt_const p)
  refine ⟨?_,harmonic_chart_spatial_log_norm_subharmonic hh (by simpa only [X,fderiv_sub_const] using iso) (sub_ne_zero.mpr away)⟩
  let f (i:Fin 3) (w:ℂ):=X w i
  have an(i:Fin 3):AnalyticAt ℝ (f i) z:=_root_.HarmonicAt.analyticAt ((hh.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i))
  let Q:=fun w:ℂ=>f 0 w*f 0 w+f 1 w*f 1 w+f 2 w*f 2 w
  have eq(w:ℂ):Q w=‖X w‖^2:=by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot];simp only [Q,f,dotProduct,Fin.sum_univ_three]
  have aq:AnalyticAt ℝ Q z:=((an 0).mul (an 0)).add ((an 1).mul (an 1)) |>.add ((an 2).mul (an 2))
  have pos:0<Q z:=by rw [eq];exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr away))
  have id:(fun w=>Real.log ‖X w‖)=fun w=>(1/2:ℝ)*Real.log (Q w):=funext fun w=>by rw [eq,Real.log_pow];push_cast;ring
  change AnalyticAt ℝ (fun w=>Real.log ‖X w‖) z
  rw [id]
  exact analyticAt_const.mul ((analyticAt_log pos).comp aq)

/-- In any spatial frame the exterior CKMR potential on a harmonic
conformal disk in a bounded slab is proper and eventually superharmonic. -/
theorem every_physical_conformal_disk_in_an_arbitrary_finite_slab_has_a_proper_exterior_ckmr_potential
    {Z:ℂ→E3}(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖))
    {n:E3}(nu:‖n‖=1){lo hi:ℝ}(p:E3)(slab:∀z∈complexUnitDisk,inner ℝ (Z z) n∈Ioo lo hi):
    let r:=fun z=>‖Z z-p‖
    ∃Q:ℂ→ℝ,(∀z∈complexUnitDisk,ContinuousAt Q z) ∧
      (∃R₀:ℝ,∀z∈complexUnitDisk,R₀<r z→AnalyticAt ℝ (-Q) z ∧ 0≤(Δ (-Q)) z) ∧
      ∀K:ℝ,∃R:ℝ,∀z∈complexUnitDisk,R<r z→K<Q z:=by
  intro r
  obtain ⟨O,align⟩:=exists_isometry_with_prescribed_third_coordinate n nu
  let Y:=O ∘ Z
  have rotated(z:ℂ)(hz:z∈complexUnitDisk):HarmonicAt Y z ∧
      (inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖):=by
    let T:=O.toContinuousLinearEquiv.toContinuousLinearMap
    have data:=geo z hz
    have der:fderiv ℝ Y z=T.comp (fderiv ℝ Z z):=(T.hasFDerivAt.comp z (data.1.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
    refine ⟨data.1.comp_CLM T,?_⟩
    rw [der]
    change inner ℝ (O (fderiv ℝ Z z 1)) (O (fderiv ℝ Z z I))=0 ∧ ‖O (fderiv ℝ Z z 1)‖=‖O (fderiv ℝ Z z I)‖
    simpa only [O.inner_map_map,O.norm_map] using data.2
  let i:Fin 3:=0
  let j:Fin 3:=1
  let k:Fin 3:=2
  have sum(f:Fin 3→ℝ):∑s,f s=f i+f j+f k:=Fin.sum_univ_three f
  let C:=fun (j:Fin 3)(z:ℂ)=>(Y z) j
  let ρ:=fun z=>C i z*C i z+C j z*C j z
  let Q:=fun z=>Real.log (max 1 (ρ z))-2*(C k z*C k z)
  let F:=fun z=>Real.log (ρ z)-2*(C k z*C k z)
  have data(z:ℂ)(hz:z∈complexUnitDisk): (∀i,HarmonicAt (C i) z) ∧
      ((planePartial 1 (C i) z)^2+(planePartial 1 (C j) z)^2+(planePartial 1 (C k) z)^2=
      (planePartial I (C i) z)^2+(planePartial I (C j) z)^2+(planePartial I (C k) z)^2) ∧
      planePartial 1 (C i) z*planePartial I (C i) z+planePartial 1 (C j) z*planePartial I (C j) z+
      planePartial 1 (C k) z*planePartial I (C k) z=0:=by
    obtain ⟨harm,iso⟩:=rotated z hz
    obtain ⟨hc,len,orth⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
    change (∑v:Fin 3,(planePartial 1 (C v) z)^2)=(∑v:Fin 3,(planePartial I (C v) z)^2) at len
    change (∑v:Fin 3,planePartial 1 (C v) z*planePartial I (C v) z)=0 at orth
    rw [sum,sum] at len
    rw [sum] at orth
    exact ⟨hc,len,orth⟩
  let B:=max |lo| |hi|
  have bh(z:ℂ)(hz:z∈complexUnitDisk):(C k z)^2≤B^2:=by
    have bound:C k z∈Ioo lo hi:=by change (Y z) k∈Ioo lo hi;exact (align (Z z)).symm ▸ slab z hz
    have bv:|C k z|≤B:=abs_le.mpr ⟨by dsimp [B];linarith only [bound.1,neg_abs_le lo,le_max_left |lo| |hi|],
      by dsimp [B];linarith only [bound.2,le_abs_self hi,le_max_right |lo| |hi|]⟩
    exact sq_le_sq.mpr (bv.trans (le_abs_self _))
  have split(z:ℂ):‖Y z‖^2=ρ z+(C k z)^2:=by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot,dotProduct,sum]
    dsimp [C,ρ];ring
  have far(L:ℝ):∃R:ℝ,∀z∈complexUnitDisk,R<r z→L<ρ z:=by
    let b:=Real.sqrt (max L 0+B^2)
    refine ⟨b+‖p‖,?_⟩
    intro z hz hr
    have tri:r z≤‖Y z‖+‖p‖:=by simpa only [r,Y,Function.comp_apply,O.norm_map] using norm_sub_le (Z z) p
    have out:b<‖Y z‖:=by linarith only [tri,hr]
    have sq: b^2<‖Y z‖^2:=(sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr out
    have bs:b^2=max L 0+B^2:=Real.sq_sqrt (add_nonneg (le_max_right _ _) (sq_nonneg _))
    linarith only [bs,sq,split z,bh z hz,le_max_left L 0]
  have cr(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt ρ z:=by
    have c(v:Fin 3):ContinuousAt (C v) z:=((data z hz).1 v).1.continuousAt
    exact ((c i).mul (c i)).add ((c j).mul (c j))
  refine ⟨Q,?_,?_,?_⟩
  · intro z hz
    have ch:=((data z hz).1 k).1.continuousAt
    have nz:max (1:ℝ) (ρ z)≠0:=(zero_lt_one.trans_le (le_max_left _ _)).ne'
    exact ((continuousAt_const.max (cr z hz)).log nz).sub (continuousAt_const.mul (ch.mul ch))
  · obtain ⟨R,away⟩:=far 1
    refine ⟨R,?_⟩
    intro z hz radius
    have large:=away z hz radius
    obtain ⟨harm,len,orth⟩:=data z hz
    obtain ⟨anf,bound⟩:=conformal_ckmr_laplacian_le_neg_height_energy (harm i) (harm j) (harm k) len orth large.le
    have localEq:Q=ᶠ[𝓝 z] F:=by
      filter_upwards [(cr z hz).eventually (lt_mem_nhds large)] with w big
      dsimp only [Q,F];rw [max_eq_right big.le]
    have minus:(-Q)=ᶠ[𝓝 z] (-F):=localEq.neg
    have af:AnalyticAt ℝ F z:=anf
    refine ⟨af.neg.congr minus.symm,?_⟩
    rw [(laplacian_congr_nhds minus).eq_of_nhds,laplacian_neg,Pi.neg_apply]
    have b:(Δ F) z≤ -2*((planePartial 1 (C k) z)^2+(planePartial I (C k) z)^2):=bound
    nlinarith only [b,sq_nonneg (planePartial 1 (C k) z),sq_nonneg (planePartial I (C k) z)]
  · intro K
    obtain ⟨R,away⟩:=far (Real.exp (K+2*B^2))
    refine ⟨R,?_⟩
    intro z hz radius
    have gt:=lt_of_lt_of_le (away z hz radius) (le_max_right 1 (ρ z))
    have lg:K+2*B^2<Real.log (max 1 (ρ z)):=by
      rw [←Real.log_exp (K+2*B^2)]
      exact Real.log_lt_log (Real.exp_pos _) gt
    dsimp only [Q]
    nlinarith only [lg,bh z hz]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_translated_logarithmic_radius_is_analytic_subharmonic_on_every_physical_conformal_disk
#print axioms TwoAxisHelicoid.Paper.every_physical_conformal_disk_in_an_arbitrary_finite_slab_has_a_proper_exterior_ckmr_potential
