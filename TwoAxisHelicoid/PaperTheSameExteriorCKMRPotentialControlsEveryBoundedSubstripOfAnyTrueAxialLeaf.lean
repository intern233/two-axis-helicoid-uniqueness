import TwoAxisHelicoid.PaperTranslatedLogRadiusIsSubharmonicInTheTrueAxialDisk
import TwoAxisHelicoid.PaperCKMRArbitraryConformalChart
import TwoAxisHelicoid.ConformalDomainStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix Laplacian
open scoped Topology RealInnerProductSpace ContDiff

/-- On either actual axis, the exterior CKMR potential, truncated at
horizontal radius one, is continuous on the full reflected disk, proper
along every spatially escaping sequence in the finite slab, and
superharmonic beyond a fixed distance from any prescribed pole. -/
theorem TrueAxisDiameterParameter.exterior_ckmr_potential_on_each_closed_subslab_of_an_arbitrary_axial_leaf
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)
    (axis:m=e1 ∨ m=e3)(p:E3):
    let r:=fun z=>‖h.W (h.forward z)-p‖
    ∃Q:ℂ→ℝ,(∀z∈complexUnitDisk,ContinuousAt Q z) ∧
      ∀lo hi:ℝ,(∃R₀:ℝ,∀z∈complexUnitDisk,inner ℝ (h.W (h.forward z)) m∈Icc lo hi→R₀<r z→AnalyticAt ℝ (-Q) z ∧ 0≤(Δ (-Q)) z) ∧
      ∀K:ℝ,∃R:ℝ,∀z∈complexUnitDisk,inner ℝ (h.W (h.forward z)) m∈Icc lo hi→R<r z→K<Q z:=by
  intro r
  let Y:=h.W ∘ h.forward
  have coords:∃i j k:Fin 3,(∀y:E3,inner ℝ y m=y k) ∧ ∀f:Fin 3→ℝ,∑s,f s=f i+f j+f k:=by
    rcases axis with rfl|rfl
    · refine ⟨1,2,0,fun y=>?_,fun f=>?_⟩
      · simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
      · rw [Fin.sum_univ_three];ring
    · exact ⟨0,1,2,inner_e3,Fin.sum_univ_three⟩
  obtain ⟨i,j,k,height,sum⟩:=coords
  let C:=fun (j:Fin 3)(z:ℂ)=>(Y z) j
  let ρ:=fun z=>C i z*C i z+C j z*C j z
  let Q:=fun z=>Real.log (max 1 (ρ z))-2*(C k z*C k z)
  let F:=fun z=>Real.log (ρ z)-2*(C k z*C k z)
  have data(z:ℂ)(hz:z∈complexUnitDisk): (∀i,HarmonicAt (C i) z) ∧
      ((planePartial 1 (C i) z)^2+(planePartial 1 (C j) z)^2+(planePartial 1 (C k) z)^2=
      (planePartial I (C i) z)^2+(planePartial I (C j) z)^2+(planePartial I (C k) z)^2) ∧
      planePartial 1 (C i) z*planePartial I (C i) z+planePartial 1 (C j) z*planePartial I (C j) z+
      planePartial 1 (C k) z*planePartial I (C k) z=0:=by
    obtain ⟨harm,iso,_⟩:=h.forward_physical_geometry hz
    obtain ⟨hc,len,orth⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
    change (∑v:Fin 3,(planePartial 1 (C v) z)^2)=(∑v:Fin 3,(planePartial I (C v) z)^2) at len
    change (∑v:Fin 3,planePartial 1 (C v) z*planePartial I (C v) z)=0 at orth
    rw [sum,sum] at len
    rw [sum] at orth
    exact ⟨hc,len,orth⟩
  have cr(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt ρ z:=by
    have c(v:Fin 3):ContinuousAt (C v) z:=((data z hz).1 v).1.continuousAt
    exact ((c i).mul (c i)).add ((c j).mul (c j))
  refine ⟨Q,?_,?_⟩
  · intro z hz
    have ch:=((data z hz).1 k).1.continuousAt
    have nz:max (1:ℝ) (ρ z)≠0:=(zero_lt_one.trans_le (le_max_left _ _)).ne'
    exact ((continuousAt_const.max (cr z hz)).log nz).sub (continuousAt_const.mul (ch.mul ch))
  intro lo hi
  let B:=max |lo| |hi|
  have bh(z:ℂ)(hgt:inner ℝ (Y z) m∈Icc lo hi):(C k z)^2≤B^2:=by
    have bound:C k z∈Icc lo hi:=by change (Y z) k∈Icc lo hi;rw [←height];exact hgt
    have bv:|C k z|≤B:=abs_le.mpr ⟨by dsimp [B];linarith only [bound.1,neg_abs_le lo,le_max_left |lo| |hi|],
      by dsimp [B];linarith only [bound.2,le_abs_self hi,le_max_right |lo| |hi|]⟩
    exact sq_le_sq.mpr (bv.trans (le_abs_self _))
  have split(z:ℂ):‖Y z‖^2=ρ z+(C k z)^2:=by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot,dotProduct,sum]
    dsimp [C,ρ];ring
  have far(L:ℝ):∃R:ℝ,∀z:ℂ,inner ℝ (Y z) m∈Icc lo hi→R<r z→L<ρ z:=by
    let b:=Real.sqrt (max L 0+B^2)
    refine ⟨b+‖p‖,?_⟩
    intro z hgt hr
    have tri:r z≤‖Y z‖+‖p‖:=norm_sub_le _ _
    have out:b<‖Y z‖:=by linarith only [tri,hr]
    have sq: b^2<‖Y z‖^2:=(sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr out
    have bs:b^2=max L 0+B^2:=Real.sq_sqrt (add_nonneg (le_max_right _ _) (sq_nonneg _))
    linarith only [bs,sq,split z,bh z hgt,le_max_left L 0]
  constructor
  · obtain ⟨R,away⟩:=far 1
    refine ⟨R,?_⟩
    intro z hz hgt radius
    have large:=away z hgt radius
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
    intro z hz hgt radius
    have gt:=lt_of_lt_of_le (away z hgt radius) (le_max_right 1 (ρ z))
    have lg:K+2*B^2<Real.log (max 1 (ρ z)):=by
      rw [←Real.log_exp (K+2*B^2)]
      exact Real.log_lt_log (Real.exp_pos _) gt
    dsimp only [Q]
    nlinarith only [lg,bh z hgt]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.exterior_ckmr_potential_on_each_closed_subslab_of_an_arbitrary_axial_leaf

