import TwoAxisHelicoid.PaperActualFirstConnectingSphereHasRadialHighCurvatureMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At a common attachment the two original arms force a genuine radial
normal and a quantitative curvature lower bound as long as the perturbed
exhaustion has a positively rescaled squared-radius germ at that point. -/
theorem physical_radial_normal_and_curvature_at_a_shifted_true_attachment
    (s:PaperSurface)(p o:s.carrier)(g:s.carrier→ℝ){h A k:ℝ}(pos:0<A)
    (level:g o=h)(germ:g=ᶠ[𝓝 o] (fun w=>A*‖coordinateToEuclidean (s.position w)‖^2+k))
    (inside:o∈closure (connectedComponentIn {z|g z<h} p))
    (outside:o∈closure ({z|g z≤h}\closure (connectedComponentIn {z|g z<h} p))):
    let X:=coordinateToEuclidean ∘ s.position
    1/2<‖X o‖*surfaceCurvatureScale s.position o ∧
    ∀N:E3→E3,IsGeometricUnitNormalField s.image N→N (X o)=‖X o‖⁻¹ • X o ∨ N (X o)= -(‖X o‖⁻¹ • X o):=by
  intro X
  let c:=‖X o‖
  let e:=chartAt ℂ o
  let z:=e o
  let Q:=fun w:ℂ=>‖X (e.symm w)‖^2
  have src:o∈e.source:=mem_chart_source ℂ o
  have scat:ContDiffAt ℝ ∞ (X ∘ e.symm) z:=
    coordinateToEuclidean.contDiff.contDiffAt.comp _ ((s.regular_charts o) z (e.map_source src)).1
  have sq:ContDiffAt ℝ ∞ Q z:=scat.norm_sq (𝕜:=ℝ)
  have hover:h=A*c^2+k:=level.symm.trans germ.eq_of_nhds
  have critical:fderiv ℝ Q z=0:=by
    by_contra non
    obtain ⟨v,nz⟩:∃v:ℂ,fderiv ℝ Q z v≠0:=by
      by_contra! all
      exact non (ContinuousLinearMap.ext all)
    let F:=fun w=>Q w-c^2
    have der:fderiv ℝ F z=fderiv ℝ Q z:=((sq.differentiableAt (by simp)).hasFDerivAt.sub_const (c^2)).fderiv
    obtain ⟨b,zb,formula,_,_⟩:=regular_real_level_coordinate (sq.sub contDiffAt_const) ⟨v,by change fderiv ℝ F z v≠0;rwa [der]⟩
    let E:=e.trans b
    have near:o∈E.source:=⟨src,zb⟩
    obtain ⟨V,Vsub,Vo,ov⟩:=mem_nhds_iff.mp germ
    let J:=E.restr V
    have js:J.source=E.source∩V:=E.restr_source' V Vo
    have jv:o∈J.source:=js ▸ ⟨near,ov⟩
    have value(q:s.carrier)(jq:q∈J.source): (J q).1=‖X q‖^2-c^2 ∧ g q=A*‖X q‖^2+k:=by
      rw [js] at jq
      refine ⟨?_,Vsub jq.2⟩
      change (b (e q)).1=_
      rw [formula];change ‖X (e.symm (e q))‖^2-c^2=_
      rw [e.left_inv jq.1.1]
    apply first_merger_attachment_excludes_regular_cut_chart g p o h inside outside J jv
    · intro q jq
      obtain ⟨left,right⟩:=value q jq
      rw [left,right,hover,add_lt_add_iff_right,mul_lt_mul_iff_right₀ pos,sub_lt_zero]
    · intro q jq bound
      obtain ⟨left,right⟩:=value q jq
      rw [right,hover,add_le_add_iff_right,mul_le_mul_iff_right₀ pos] at bound
      rwa [left,sub_nonpos]
  have high:1/2<c*surfaceCurvatureScale s.position o:=by
    by_contra! small
    obtain ⟨J,_,_,_,_,model⟩:=physical_squared_distance_has_smooth_minimum_chart s.position o 0 (s.regular_charts o)
      (s.minimal o) (by simp only [sub_zero];exact small) (by simp only [sub_zero];exact critical)
    have localMin:∀ᶠ w in 𝓝 o,h≤g w:=by
      filter_upwards [model,germ] with w eq gw
      change ‖X w-0‖^2=‖X o-0‖^2+‖J w‖^2 at eq
      rw [sub_zero,sub_zero] at eq
      rw [hover,gw,add_le_add_iff_right,mul_le_mul_iff_right₀ pos]
      change ‖X o‖^2≤‖X w‖^2
      linarith only [eq,sq_nonneg ‖J w‖]
    obtain ⟨w,hit,hw⟩:=((mem_closure_iff_frequently.mp inside).and_eventually localMin).exists
    exact (show g w<h from connectedComponentIn_subset _ p hit).not_ge hw
  have cp:0<c:=lt_of_le_of_ne (norm_nonneg _) (by intro eq;rw [←eq,zero_mul] at high;norm_num at high)
  refine ⟨high,?_⟩
  intro N normal
  let D:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ e.symm) z)
  have eo:o∈e.source:=mem_chart_source ℂ o
  obtain ⟨sm,inj⟩:=s.regular_charts o z (e.map_source eo)
  have linear:Injective D:=surfaceCartesianEquiv.symm.injective.comp inj
  have uy:‖c⁻¹ • X o‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr cp.le),inv_mul_cancel₀ cp.ne']
  have radial(v:ℂ):inner ℝ (D v) (c⁻¹ • X o)=0:=by
    have df:=physical_squared_radius_first_derivative (sm.differentiableAt (by simp)) (0:E3) v
    simp only [sub_zero] at df
    change fderiv ℝ (fun w=>‖X (e.symm w)‖^2) z v=2*inner ℝ (X (e.symm (e o))) (D v) at df
    rw [critical,e.left_inv eo] at df
    have eq:inner ℝ (X o) (D v)=0:=by linarith only [show 0=2*inner ℝ (X o) (D v) from df]
    rw [real_inner_smul_right,show inner ℝ (D v) (X o)=0 from (real_inner_comm _ _).trans eq,mul_zero]
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  exact regular_plane_unit_normal_choices linear uy (unit o) radial (orth o)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_radial_normal_and_curvature_at_a_shifted_true_attachment

