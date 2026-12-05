import TwoAxisHelicoid.PaperEveryShallowRadialRayOnAnActualPositivePrimaryLeafHasAUniqueContinuousAngularContinuationThroughEveryPointOfOneWholeTwoSidedQuadraticLogarithmicHorn
import TwoAxisHelicoid.PaperStrictPhysicalHeightOrderAtOneMarkPropagatesAcrossEveryConnectedParameterSetOfShallowTruePrimaryLiftsWithTheSamePlaneProjection
import TwoAxisHelicoid.PaperEveryGenuinePositivePrimaryGapLeafHasTwoJointPhysicalGraphsOnOneWholeSignedLogarithmicQuadrantWithStrictOneTurnInterleavingAndSquareRootHeightGrowth
set_option maxHeartbeats 1300000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_actual_positive_primary_gap_leaf_has_two_genuine_strictly_ordered_sheets_over_a_whole_two_sided_quadratic_angular_horn_agreeing_with_its_interleaved_spirals_on_their_common_quadrant
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b)(T:ℝ){ε:ℝ}(ep:0<ε):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y Z:C(ℂ,E3),∃F G:ℂ→E3,
    (∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=Complex.exp z*(R:ℂ) ∧
      0<h (Y (z+(k:ℂ)*I)) ∧ h (Y (z+(k:ℂ)*I))<h (Z z) ∧ h (Z z)<h (Y z) ∧ h (Y z)<ε*R*Real.exp (z.re/2)) ∧
    ContinuousOn F (primaryQuadraticAngularHorn L) ∧ ContinuousOn G (primaryQuadraticAngularHorn L) ∧
    ∀z∈primaryQuadraticAngularHorn L,F z∈D.atlas.leaf x ∧ G z∈D.atlas.leaf x ∧
      P (F z)=Complex.exp z*(R:ℂ) ∧ P (G z)=Complex.exp z*(R:ℂ) ∧
      0<h (G z) ∧ h (G z)<h (F z) ∧ h (F z)≤ε*R*Real.exp (5*z.re/8) ∧
      (0≤z.im/k → F z=Y z ∧ G z=Z z):=by
  intro P h
  obtain ⟨L,lp,B,bp,d,dp,horn⟩:=every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations D flat normal
  obtain ⟨S,_,κ,κp,ord⟩:=on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone (T:=unitInterval) D flat normal
  let δ:=min ε (min d κ)/2
  have ds:0< min ε (min d κ):=lt_min ep (lt_min dp κp)
  have δp:0<δ:=half_pos ds
  have small:δ< min ε (min d κ):=half_lt_self ds
  have leps:δ≤ε:=small.le.trans (min_le_left _ _)
  have ld:δ<d:=small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have lk:δ<κ:=small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R,far,k,ak,Y,Z,land,orig⟩:=each_actual_positive_primary_gap_leaf_contains_two_physical_logarithmic_quadrants_with_the_exact_exponential_projection_strict_consecutive_height_interleaving_and_square_root_growth D flat normal ws nz wh xr xp gap (max T (max B S)) δp
  have rp:0<R:=(le_max_right _ _).trans_lt far
  have br:B<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have sr:S<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have nflat:=gap _ ⟨xp,le_rfl⟩
  let W:=primaryQuadraticAngularHorn L
  let path(z:ℂ)(t:unitInterval):ℂ:=⟨z.re,t.val*z.im⟩
  have pc(z:ℂ):Continuous (path z):=by
    rw [show path z=(fun t:unitInterval=>(z.re:ℂ)+((t.val*z.im:ℝ):ℂ)*I) by funext t;apply Complex.ext <;> simp [path]]
    fun_prop
  have field(A:C(ℂ,E3))(which:A=Y ∨ A=Z):∃F:ℂ→E3,ContinuousOn F W ∧ ∀z∈W,F z∈D.atlas.leaf x ∧
      P (F z)=Complex.exp z*(R:ℂ) ∧ h (F z)∈Ioc (0:ℝ) (δ*R*Real.exp (5*z.re/8)) ∧ (0≤z.im/k → F z=A z):=by
    let p:C(ℝ,E3):=A.comp ⟨Complex.ofReal,Complex.continuous_ofReal⟩
    obtain ⟨F,cf,extend⟩:=horn x xr nflat br ⟨δp,ld⟩ p (by
      intro u up
      obtain ⟨py,pz,ps,lo,hi,ub⟩:=orig (u:ℂ) up.le (by simp)
      rcases which with rfl|rfl
      · exact ⟨(land _).1,by change P (A (u:ℂ))=(Real.exp u:ℂ)*(R:ℂ);simpa only [Complex.ofReal_exp] using py,ps.trans (lo.trans hi),ub.le⟩
      · exact ⟨(land _).2,by change P (A (u:ℂ))=(Real.exp u:ℂ)*(R:ℂ);simpa only [Complex.ofReal_exp] using pz,ps.trans lo,(hi.trans ub).le⟩)
    refine ⟨F,cf,?_⟩
    intro z zw
    obtain ⟨mem,pr,hb,lift⟩:=extend z zw
    refine ⟨mem,pr,hb,?_⟩
    intro angle
    let g:C(unitInterval,E3):=A.comp ⟨path z,pc z⟩
    have g0:g 0=p z.re:=congrArg A (Complex.ext rfl (zero_mul _))
    have eq:=lift g g0 (by
      intro t
      have zr:0≤(path z t).re:=by change 0≤z.re;have a:=zw.1;linarith
      have zi:0≤(path z t).im/k:=by change 0≤t.val*z.im/k;rw [mul_div_assoc];exact mul_nonneg t.property.1 angle
      obtain ⟨py,pz,_⟩:=orig (path z t) zr zi
      rcases which with rfl|rfl
      · exact ⟨(land _).1,py⟩
      · exact ⟨(land _).2,pz⟩)
    exact eq.symm.trans (congrArg A (Complex.ext rfl (one_mul _)))
  obtain ⟨F,cf,af⟩:=field Y (Or.inl rfl)
  obtain ⟨G,cg,ag⟩:=field Z (Or.inr rfl)
  refine ⟨L,lp,R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt far) rp,k,ak,Y,Z,F,G,land,?_,cf,cg,?_⟩
  · intro z zx zy
    obtain ⟨py,pz,ps,lo,hi,ub⟩:=orig z zx zy
    exact ⟨py,pz,ps,lo,hi,ub.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right leps rp.le) (Real.exp_pos _).le)⟩
  intro z zw
  have ins(t:unitInterval):path z t∈W:=by
    refine ⟨zw.1,lt_of_le_of_lt ?_ zw.2⟩
    change |t.val*z.im|≤|z.im|
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
  let f:C(unitInterval,E3):=⟨G ∘ path z,cg.comp_continuous (pc z) ins⟩
  let g:C(unitInterval,E3):=⟨F ∘ path z,cf.comp_continuous (pc z) ins⟩
  have zr:0<z.re:=by have a:=zw.1;linarith
  have lo:h (f 0)<h (g 0):=by
    change h (G (path z 0))<h (F (path z 0))
    have a:0≤(path z 0).im/k:=by simp [path]
    rw [(ag _ (ins 0)).2.2.2 a,(af _ (ins 0)).2.2.2 a]
    exact (orig (path z 0) zr.le a).2.2.2.2.1
  have strictly:=ord x xr nflat f g (by
    intro t
    obtain ⟨mem,pr,hb,_⟩:=ag _ (ins t)
    obtain ⟨other,proj,_,_⟩:=af _ (ins t)
    have wide:R*Real.exp z.re≤‖f t‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      change R*Real.exp z.re≤‖P (G (path z t))‖
      rw [pr,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
    refine ⟨mem,other,pr.trans proj.symm,sr.trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zr.le)).trans wide),?_⟩
    change |h (G (path z t))|<_
    rw [abs_of_pos hb.1]
    apply lt_of_le_of_lt hb.2
    change δ*R*Real.exp (5*z.re/8)<κ*‖f t‖
    calc
      _ ≤ δ*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le)
      _ < κ*(R*Real.exp z.re):=mul_lt_mul_of_pos_right lk (mul_pos rp (Real.exp_pos _))
      _ ≤ _:=mul_le_mul_of_nonneg_left wide κp.le) 0 1 lo
  change h (G (path z 1))<h (F (path z 1)) at strictly
  rw [show path z 1=z from Complex.ext rfl (one_mul _)] at strictly
  exact ⟨(af _ zw).1,(ag _ zw).1,(af _ zw).2.1,(ag _ zw).2.1,(ag _ zw).2.2.1.1,strictly,
    (af _ zw).2.2.1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right leps rp.le) (Real.exp_pos _).le),
    fun a=>⟨(af _ zw).2.2.2 a,(ag _ zw).2.2.2 a⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_positive_primary_gap_leaf_has_two_genuine_strictly_ordered_sheets_over_a_whole_two_sided_quadratic_angular_horn_agreeing_with_its_interleaved_spirals_on_their_common_quadrant
