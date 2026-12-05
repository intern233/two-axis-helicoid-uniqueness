import TwoAxisHelicoid.PaperTheUnionOfATwoSidedQuadraticAngularHornWithTheWholeDescendingExteriorQuadrantIsOpenStableUnderOneFullTurnAndContainsEveryRadialAngularContraction
import TwoAxisHelicoid.PaperEveryShallowRadialRayOnAnActualPositivePrimaryLeafHasAUniqueContinuousAngularContinuationThroughEveryPointOfOneWholeTwoSidedQuadraticLogarithmicHorn
import TwoAxisHelicoid.PaperStrictPhysicalHeightOrderAtOneMarkPropagatesAcrossEveryConnectedParameterSetOfShallowTruePrimaryLiftsWithTheSamePlaneProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{R ε k:ℝ},B<R → ε∈Ioo (0:ℝ) d → k≠0 → Complex.exp ((k:ℂ)*I)=1 → ∀Y:C(ℂ,E3),
    (∀z,Y z∈D.atlas.leaf x) → (∀z:ℂ,0≤z.re → 0≤z.im/k →
      P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<h (Y (z+k • I)) ∧ h (Y (z+k • I))<h (Y z) ∧ h (Y z)≤ε*R*Real.exp (z.re/2)) →
    ∃E:ℂ→E3,ContinuousOn E (primarySignedAngularDomain L k) ∧
      ∀z∈primarySignedAngularDomain L k,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧
       h (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧ (0≤z.im/k → E z=Y z) ∧ h (E (z+k • I))<h (E z):=by
  classical
  intro P h
  obtain ⟨L,lp,B,bp,d,dp,horn⟩:=every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations D flat normal
  obtain ⟨S,sp,κ,κp,ord⟩:=on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone (T:=unitInterval) D flat normal
  refine ⟨L,lp,max B S,bp.trans_le (le_max_left _ _),min d κ,lt_min dp κp,?_⟩
  intro x xr nf R ε k far low kn per Y land graph
  have rp:0<R:=(bp.trans_le (le_max_left _ _)).trans far
  have lk:=low.2.trans_le (min_le_right d κ)
  let W:=primaryQuadraticAngularHorn L
  let Q:Set ℂ:={z|4*L<z.re ∧ 0<z.im/k}
  let U:=primarySignedAngularDomain L k
  let p:C(ℝ,E3):=Y.comp ⟨Complex.ofReal,Complex.continuous_ofReal⟩
  obtain ⟨F,cf,ext⟩:=horn x xr nf ((le_max_left _ _).trans_lt far) ⟨low.1,low.2.trans_le (min_le_left _ _)⟩ p (by
    intro u up
    obtain ⟨pr,ps,lt,ub⟩:=graph (u:ℂ) up.le (by simp)
    exact ⟨land _,by change P (Y (u:ℂ))=(Real.exp u:ℂ)*(R:ℂ);simpa only [Complex.ofReal_exp] using pr,ps.trans lt,ub⟩)
  let path(z:ℂ)(t:unitInterval):ℂ:=⟨z.re,t.val*z.im⟩
  have pc(z:ℂ):Continuous (path z):=by
    rw [show path z=(fun t:unitInterval=>(z.re:ℂ)+((t.val*z.im:ℝ):ℂ)*I) by funext t;apply Complex.ext <;> simp [path]]
    fun_prop
  have same(z:ℂ)(zw:z∈W)(angle:0≤z.im/k):F z=Y z:=by
    let g:C(unitInterval,E3):=Y.comp ⟨path z,pc z⟩
    have g0:g 0=p z.re:=congrArg Y (Complex.ext rfl (zero_mul _))
    have eq:=(ext z zw).2.2.2 g g0 (by
      intro t
      have zr:0≤(path z t).re:=by change 0≤z.re;have a:=zw.1;linarith
      have zi:0≤(path z t).im/k:=by change 0≤t.val*z.im/k;rw [mul_div_assoc];exact mul_nonneg t.property.1 angle
      exact ⟨land _,(graph _ zr zi).1⟩)
    exact eq.symm.trans (congrArg Y (Complex.ext rfl (one_mul _)))
  let E(z:ℂ):=if z∈W then F z else Y z
  have hornE(z:ℂ)(hz:z∈W):E z=F z:=ite_eq_left hz
  have origE(z:ℂ)(hz:0≤z.im/k):E z=Y z:=by by_cases m:z∈W;exact (hornE z m).trans (same z m hz);exact ite_eq_right m
  have ce:ContinuousOn E U:=(cf.congr hornE).union_of_isOpen (Y.continuous.continuousOn.congr (fun z (hz:z∈Q)=>origE z hz.2.le)) (primaryQuadraticAngularHorn_open L) ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k)))
  have field(z:ℂ)(zu:z∈U):E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)):=by
    rcases zu with zw|zq
    · rw [hornE z zw];exact ⟨(ext z zw).1,(ext z zw).2.1,(ext z zw).2.2.1⟩
    · have zr:0≤z.re:=by have r:=zq.1;linarith
      rw [origE z zq.2.le]
      obtain ⟨pr,ps,lt,ub⟩:=graph z zr zq.2.le
      exact ⟨land _,pr,ps.trans lt,ub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg low.1.le rp.le))⟩
  refine ⟨E,ce,?_⟩
  intro z zu
  refine ⟨(field z zu).1,(field z zu).2.1,(field z zu).2.2,origE z,?_⟩
  have ins(t:unitInterval):path z t∈U:=primarySignedAngularDomain_contract (zero_lt_one.trans_le lp) zu t
  let F₀:C(unitInterval,E3):=⟨fun t=>E (path z t),ce.comp_continuous (pc z) ins⟩
  let F₁:C(unitInterval,E3):=⟨fun t=>E (path z t+k • I),ce.comp_continuous ((pc z).add continuous_const) (fun t=>primarySignedAngularDomain_turn kn (ins t))⟩
  have zr:0≤z.re:=by have r:=primarySignedAngularDomain_real zu;linarith
  have z0:0≤(path z 0).im/k:=by simp [path]
  have z1:0≤(path z 0+k • I).im/k:=by simp [path,kn]
  have lo:h (F₁ 0)<h (F₀ 0):=by
    change h (E (path z 0+k • I))<h (E (path z 0))
    rw [origE _ z1,origE _ z0]
    exact (graph (path z 0) zr z0).2.2.1
  have strictly:=ord x xr nf F₁ F₀ (by
    intro t
    obtain ⟨m₁,p₁,h₁⟩:=field _ (primarySignedAngularDomain_turn kn (ins t))
    obtain ⟨m₀,p₀,_⟩:=field _ (ins t)
    have re:(path z t+k • I).re=z.re:=by simp [path]
    have proj:P (F₁ t)=P (F₀ t):=by rw [show P (F₁ t)=_ from p₁,show P (F₀ t)=_ from p₀,Complex.exp_add,Complex.real_smul,per,mul_one]
    have wide:R*Real.exp z.re≤‖F₁ t‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      rw [show P (F₁ t)=_ from p₁,norm_mul,Complex.norm_exp,re,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
    refine ⟨m₁,m₀,proj,((le_max_right _ _).trans_lt far).trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zr)).trans wide),?_⟩
    change |h (E (path z t+k • I))|<κ*‖F₁ t‖
    rw [abs_of_pos h₁.1]
    apply lt_of_le_of_lt h₁.2
    rw [re]
    calc
      ε*R*Real.exp (5*z.re/8) ≤ ε*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg low.1.le rp.le)
      _ < κ*(R*Real.exp z.re):=mul_lt_mul_of_pos_right lk (mul_pos rp (Real.exp_pos _))
      _ ≤ _:=mul_le_mul_of_nonneg_left wide κp.le) 0 1 lo
  change h (E (path z 1+k • I))<h (E (path z 1)) at strictly
  rwa [show path z 1=z from Complex.ext rfl (one_mul _)] at strictly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation
