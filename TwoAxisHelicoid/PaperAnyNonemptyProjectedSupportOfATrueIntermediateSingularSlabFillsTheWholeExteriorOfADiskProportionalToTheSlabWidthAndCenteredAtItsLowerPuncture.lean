import TwoAxisHelicoid.PaperCMFourAndTheTrueTangentSheetsExcludeAnyHorizontalProjectionBoundaryFartherThanAUniversalMultipleOfTheSlabWidthFromItsLowerSecondarySingularity
import TwoAxisHelicoid.PaperEveryVerticalCutThroughASlabSupportPointHasAWholeHalfLineOfRealCoordinatesInsideEveryArbitrarilyThinVerticalStripIncludingCutsThroughEitherSingularPuncture
import TwoAxisHelicoid.ComplexExteriorConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

private theorem a_uniformly_thick_planar_set_meeting_the_exterior_of_a_closed_disk_fills_the_whole_exterior
    (E:Set ℂ)(c:ℂ){R d:ℝ}(Rp:0≤R)(dp:0<d)
    (hit:∃z∈E,R<dist z c)(thick:∀z∈E,R<dist z c→ball z d⊆E):
    ∀z:ℂ,R<dist z c→z∈E := by
  let U: Set ℂ:={z|R<dist z c}
  have op:IsOpen U:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have con:IsPreconnected U:=by
    have cc:=(complex_norm_exterior_isPreconnected Rp).image (fun z:ℂ=>z+c) (continuous_id.add continuous_const).continuousOn
    convert cc using 1
    ext z
    constructor
    · intro h
      change R<dist z c at h
      exact ⟨z-c,by change R<‖z-c‖;rwa [←dist_eq_norm],sub_add_cancel _ _⟩
    · rintro ⟨v,h,rfl⟩
      change R<‖v‖ at h
      change R<dist (v+c) c
      simpa only [dist_eq_norm,add_sub_cancel_right] using h
  have filled(z:ℂ)(zu:z∈U)(zc:z∈closure E):z∈E:=by
    obtain ⟨u,⟨uu,ud⟩,ue⟩:=mem_closure_iff.mp zc (U∩ball z d) (op.inter isOpen_ball) ⟨zu,mem_ball_self dp⟩
    exact thick u ue uu (mem_ball.mpr ((dist_comm z u).trans_lt ud))
  let T:Set U:=(Subtype.val:U→ℂ) ⁻¹' closure E
  have closed:IsClosed T:=isClosed_closure.preimage continuous_subtype_val
  have opened:IsOpen T:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z zt
    have ez:=filled z z.property zt
    exact continuous_subtype_val.continuousAt (Filter.mem_of_superset (ball_mem_nhds (z:ℂ) dp)
      ((thick z ez z.property).trans subset_closure))
  obtain ⟨v,ve,vu⟩:=hit
  let _:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp con
  have all:T=univ:=(show IsClopen T from ⟨closed,opened⟩).eq_univ ⟨⟨v,vu⟩,subset_closure ve⟩
  intro z zu
  exact filled z zu (show (⟨z,zu⟩:U)∈T from all.symm ▸ mem_univ _)

/-- Every nonempty singular slab has actual interior-height material on
every vertical fiber outside the indicated disk, including at all remote
directions in its horizontal projection. -/
theorem the_true_projected_support_between_two_secondary_singular_planes_contains_the_whole_exterior_of_a_disk_proportional_to_their_height_separation
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∃C:ℝ,0<C ∧ ∀lo∈S,∀hi∈S,
      let E:=P '' {y:E3|y∈L ∧ H y∈Ioo (H lo) (H hi)}
      E.Nonempty → ∀z:ℂ,C*(H hi-H lo)<dist z (P lo) → z∈E := by
  intro o b Z S L H P here
  obtain ⟨A,Ap,_,cover⟩:=every_true_slab_support_mark_far_from_its_projected_lower_puncture_fills_an_entire_uniformly_proportional_horizontal_disk_at_strict_interior_heights
    D nz wh flat normal p tp tz here
  refine ⟨16/A,by positivity,?_⟩
  intro lo low hi high E nonempty
  obtain ⟨_,x,⟨xl,xh⟩,rfl⟩:=nonempty
  let h:=H hi-H lo
  have hp:0<h:=sub_pos.mpr (xh.1.trans xh.2)
  let r:=2*h/A
  have rp:0<r:=by dsimp only [r];positivity
  have wide:A*r=2*h:=by dsimp only [r];field_simp [Ap.ne']
  have rr:(16/A)*h=8*r:=by dsimp only [r];ring
  have ray:=in_every_arbitrarily_thin_vertical_strip_through_a_mark_between_two_singular_levels_the_slab_support_realizes_all_real_coordinates_of_one_entire_half_line
    D nz wh flat normal p tp tz here low high xl xh.1 xh.2 (LinearIsometryEquiv.refl ℝ ℂ) 1 zero_lt_one
  let J:Set ℝ:=(fun y:E3=>(P y).re) '' {v:E3|v∈L ∧ H lo<H v ∧ H v<H hi ∧ |(P v).im-(P x).im|<1}
  change Iic (P x).re⊆J ∨ Ici (P x).re⊆J at ray
  let M:=|(P x).re|+|(P lo).re|+8*r+1
  have M1:(P x).re≤M:=by dsimp only [M];linarith only [le_abs_self (P x).re,abs_nonneg (P lo).re,rp]
  have M2:-M≤(P x).re:=by dsimp only [M];linarith only [neg_abs_le (P x).re,abs_nonneg (P lo).re,rp]
  have reach:∃z∈E,8*r<dist z (P lo):=by
    have sep(v:E3)(vh:|(P v).re|=M):8*r<dist (P v) (P lo):=by
      have tr:=abs_sub_abs_le_abs_sub (P v).re (P lo).re
      have cb:=Complex.abs_re_le_norm (P v-P lo)
      rw [Complex.sub_re,←dist_eq_norm] at cb
      rw [vh] at tr
      dsimp only [M] at tr
      linarith only [tr,cb,abs_nonneg (P x).re]
    rcases ray with left|right
    · obtain ⟨v,⟨vl,loH,hiH,_⟩,eq⟩:=left M2
      change (P v).re= -M at eq
      exact ⟨P v,⟨v,⟨vl,loH,hiH⟩,rfl⟩,sep v (by rw [eq,abs_neg,abs_of_nonneg];dsimp only [M];positivity)⟩
    · obtain ⟨v,⟨vl,loH,hiH,_⟩,eq⟩:=right M1
      change (P v).re=M at eq
      exact ⟨P v,⟨v,⟨vl,loH,hiH⟩,rfl⟩,sep v (by rw [eq,abs_of_nonneg];dsimp only [M];positivity)⟩
  change ∀z:ℂ,(16/A)*h<dist z (P lo)→z∈E
  rw [rr]
  apply a_uniformly_thick_planar_set_meeting_the_exterior_of_a_closed_disk_fills_the_whole_exterior E (P lo) (by positivity) (mul_pos Ap rp) reach
  rintro _ ⟨v,⟨vl,loH,hiH⟩,rfl⟩ outside
  exact cover lo low hi high v vl ⟨loH,hiH⟩ r rp (by rwa [dist_comm]) (by change h<A*r;rw [wide];linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_projected_support_between_two_secondary_singular_planes_contains_the_whole_exterior_of_a_disk_proportional_to_their_height_separation
