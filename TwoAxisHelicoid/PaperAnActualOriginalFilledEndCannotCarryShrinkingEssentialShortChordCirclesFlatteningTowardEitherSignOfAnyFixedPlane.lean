import TwoAxisHelicoid.PaperNoOriginalFilledEndCanHaveUniformlySouthPolarNormalsOnShrinkingEnclosingRoundProjectedCirclesWithControlledShortArcs
import TwoAxisHelicoid.PaperARotationTakingEitherPrescribedPlaneNormalToVerticalPreservesAllPhysicalHorizontalProjectionChordLengths
import TwoAxisHelicoid.PaperOneFixedSignedPoleControlsAnActualSequenceOfShrinkingEnclosingProjectedCirclesOnTheSamePlanarBlowdown
import TwoAxisHelicoid.PaperEveryProperRotationCarriesThePrescribedPhysicalUnitNormalAndOriginalFilledCoordinateExactly
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal unitInterval

/-- In any physical frame, the actual enclosing circles with bounded short
arcs cannot occur on a filled end with a fixed planar limiting normal.
The frame is rotated by a determinant-one isometry and the prescribed
holomorphic coordinate is transported unchanged on the material disk. -/
theorem an_actual_original_filled_end_cannot_have_a_sequence_of_enclosing_projected_short_arc_circles_flattening_to_either_sign_of_any_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T):
    letI:=T
    ∀(E:PuncturedComplexEnd s.image),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image →
    ∀(j:s.carrier≃ₜs.image),(∀q,(j q:E3)=coordinateToEuclidean (s.position q)) →
    ∀(a:ℕ→ℝ),(∀k,0<a k)→Tendsto a atTop (𝓝 0) →
    ∀{n m:E3}(un:‖n‖=1),m=n ∨ m= -n →
    ¬Nonempty (∀k:ℕ,EnclosingProjectedMaterialCircle s j E N (a k) un m (1/((k:ℝ)+1))):=by
  let _:=T
  intro E he j material a pos van n m un sign pack
  obtain ⟨C⟩:=pack
  have mu:‖m‖=1:=sign.elim (fun e=>e ▸ un) (fun e=>by rw [e,norm_neg,un])
  obtain ⟨R,proper,axis⟩:=paper_proper_rotation_with_prescribed_physical_height_axis (-m) (by simpa using mu)
  obtain ⟨rawP,normalP,S,hS,D,heD,chart⟩:=a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly
    (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩) normal hT R proper E he
  let _:=S
  let X:=coordinateToEuclidean ∘ s.position
  let U:=fun k=>(C k).disk '' ball 0 1
  let g:=fun (k:ℕ)(t:sphere (0:ℂ) 1)=>(C k).disk (t:ℂ)
  let Y:=fun z=>(D.coord.symm z:E3)
  have phys(k:ℕ)(t:sphere (0:ℂ) 1):Y (g k t)=R (X ((C k).lift t)):=by
    rw [show Y (g k t)=R (E.coord.symm ((C k).disk t):E3) from chart _]
    rw [←(C k).boundary t,E.coord.left_inv ((C k).source t),material]
    rfl
  have op(k:ℕ):IsOpen (U k):=(C k).disk.isOpenMap _ isOpen_ball
  have owns(k:ℕ):(0:ℂ)∈U k:=(C k).encloses
  have seq:Tendsto (fun k:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have shr(δ:ℝ)(dp:0<δ):∀ᶠ k in atTop,closure (U k)⊆ball 0 δ:=by
    filter_upwards [seq.eventually_lt_const dp] with k h
    change closure ((C k).disk '' ball 0 1)⊆_
    rw [←Homeomorph.image_closure,closure_ball (0:ℂ) (by norm_num : (0:ℝ)<1).ne']
    exact (C k).small.trans (ball_subset_ball h.le)
  have loop(k:ℕ):IsEmbedding (g k) ∧ range (g k)=frontier (U k):=by
    refine ⟨(C k).disk.isEmbedding.comp IsEmbedding.subtypeVal,?_⟩
    change range (fun t:sphere (0:ℂ) 1=>(C k).disk t)=frontier ((C k).disk '' ball 0 1)
    rw [←Homeomorph.image_frontier,frontier_ball (0:ℂ) (by norm_num : (0:ℝ)<1).ne']
    ext x
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,t.property,ht⟩
    · rintro ⟨t,ht,e⟩
      exact ⟨⟨t,ht⟩,e⟩
  have align:R.symm e3=n ∨ R.symm e3= -n:=by rw [axis];rcases sign with eq|eq <;> simp [eq]
  let H:=fun v:E3=>((R v) 0:ℂ)-Complex.I*((R v) 1:ℂ)
  obtain ⟨nrm,ch,scale⟩:=rotating_an_unoriented_reference_plane_to_horizontal_preserves_norms_and_chords_of_its_complex_projection un R align
  let Dxy:=fun k (t:sphere (0:ℂ) 1)=>a k • ((Y (g k t) 0:ℂ)-Complex.I*(Y (g k t) 1:ℂ))
  have val(k:ℕ)(t:sphere (0:ℂ) 1):Dxy k t=H (a k • X ((C k).lift t)):=by
    change a k • ((Y (g k t) 0:ℂ)-Complex.I*(Y (g k t) 1:ℂ))=_
    rw [phys]
    exact (scale (a k) (X ((C k).lift t))).symm
  have project(k:ℕ)(t:sphere (0:ℂ) 1):concentrationPlaneProjection un (a k • X ((C k).lift t))=t:=(C k).projection t
  have round(k:ℕ):(∀t,‖Dxy k t‖=1) ∧ ∀t v,‖Dxy k t-Dxy k v‖=‖(t:ℂ)-(v:ℂ)‖:=by
    constructor
    · intro t
      rw [val,nrm,project]
      exact mem_sphere_zero_iff_norm.mp t.property
    · intro t v
      rw [val,val,ch,project,project]
  have arcs(k:ℕ)(t v:sphere (0:ℂ) 1):∃β:C(unitInterval,sphere (0:ℂ) 1),β 0=t ∧ β 1=v ∧
      LipschitzWith (8*nndist t v) (fun u=>a k • Y (g k (β u))):=by
    obtain ⟨β,bt,bv,lips,_⟩:=(C k).shortArc t v
    refine ⟨β,bt,bv,?_⟩
    have equal:(fun u=>a k • Y (g k (β u)))=R ∘ (fun u=>a k • X ((C k).lift (β u))):=by
      funext u
      rw [phys,Function.comp_apply,map_smul]
    rw [equal]
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (R _) (R _) ≤ _
    rw [R.dist_map]
    exact lips.dist_le_mul u v
  apply no_filled_original_surface_has_uniformly_south_polar_normals_on_enclosing_round_projected_material_circles_with_bounded_physical_arcs rawP normalP hS D heD U op owns shr a pos van g
    (Eventually.of_forall loop) (Eventually.of_forall round) (Eventually.of_forall arcs)
  intro ε ep
  filter_upwards [seq.eventually_lt_const ep] with k ck t
  let p:=X ((C k).lift t)
  have close:dist (N p) m<1/((k:ℝ)+1):=(C k).normal t
  have last:(R (N p)) 2= -(inner ℝ (N p) m):=by
    rw [←inner_e3,←R.apply_symm_apply e3,R.inner_map_map,axis,inner_neg_right]
  change 1+(R (N (R.symm (Y (g k t))))) 2≤ε
  rw [phys,R.symm_apply_apply]
  change 1+(R (N p)) 2≤ε
  rw [last]
  have diff:1+ -(inner ℝ (N p) m)=inner ℝ (m-N p) m:=by rw [inner_sub_left,real_inner_self_eq_norm_sq,mu];ring
  rw [diff]
  calc
    _ ≤ |inner ℝ (m-N p) m|:=le_abs_self _
    _ ≤ ‖m-N p‖*‖m‖:=abs_real_inner_le_norm _ _
    _ = dist (N p) m:=by rw [mu,mul_one,dist_eq_norm,norm_sub_rev]
    _ ≤ ε:=(close.trans ck).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_original_filled_end_cannot_have_a_sequence_of_enclosing_projected_short_arc_circles_flattening_to_either_sign_of_any_plane
