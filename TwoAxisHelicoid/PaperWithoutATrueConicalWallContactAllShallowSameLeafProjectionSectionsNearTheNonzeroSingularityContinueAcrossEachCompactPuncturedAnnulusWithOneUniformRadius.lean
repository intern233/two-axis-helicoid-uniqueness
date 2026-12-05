import TwoAxisHelicoid.PaperAtEveryDistanceFromANonzeroFirstMergerSingularityEachSufficientlyShallowPositivePointOfAnyPrimaryLeafHasOneTrueProjectedGraphOfProportionalRadiusWithTwoSidedHeightAndTangentSlopeBounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem in_the_absence_of_a_cone_wall_contact_all_true_low_same_leaf_sections_continue_in_the_shallow_cone_with_one_uniform_radius_over_each_compact_annulus
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀ε>0,ε≤η → ∀a R:ℝ,0<a → a≤R → ∃r>0,
      ∀{n w:E3},w∈D.P → w≠0 → ∀flat:IsFlatBlowdownPlane D.atlas n (inner ℝ w n),
      let P:=concentrationPlaneProjection flat.1
      let h:=fun z:E3=>inner ℝ (z-w) n
      R<‖w‖/32 → ∀x:E3,∀q∈D.atlas.leaf x,q∈D.L\D.P →
      (∀z∈D.atlas.leaf x,‖P (z-w)‖∈Ioo (0:ℝ) (2*R) → h z≠ε*‖P (z-w)‖) →
      ‖P (q-w)‖∈Icc a R → h q∈Ioo (0:ℝ) (ε*‖P (q-w)‖) →
      ∃G:C(ball (P (q-w)) r,E3),(∀b,b.val=P (q-w) → G b=q) ∧
        ∀b,G b∈D.atlas.leaf x ∧ P (G b-w)=b.val ∧ h (G b)∈Ioo (0:ℝ) (ε*‖b.val‖) ∧
          ∀v∈D.atlas.tangentPlane (G b), |inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  obtain ⟨η,ep,c,cp,B,bp,chart⟩:=every_positive_sufficiently_shallow_primary_leaf_seed_near_one_nonzero_true_singularity_has_a_same_leaf_graph_of_proportional_radius_with_two_sided_height_and_small_tangent_slope D
  refine ⟨min η 1,lt_min ep zero_lt_one,?_⟩
  intro ε εp εsmall a R ap aR
  let r:=min (c*a) (a/2)
  have rp:0<r:=lt_min (mul_pos cp ap) (half_pos ap)
  refine ⟨r,rp,?_⟩
  intro n w ws nz flat P h far x q ql qr no bounds low
  have proj:‖P (q-w)‖≤dist q w:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
  have close:dist q w<‖w‖/8:=by
    have u:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (q-w) 0
    change dist (q-w) 0≤dist (P (q-w)) (P 0)+|inner ℝ n (q-w)-inner ℝ n 0| at u
    rw [map_zero,inner_zero_right,sub_zero,dist_zero_right,dist_zero_right,show inner ℝ n (q-w)=h q from real_inner_comm _ _,abs_of_pos low.1] at u
    have hle:=mul_le_mul_of_nonneg_right (εsmall.trans (min_le_right _ _)) (norm_nonneg (P (q-w)))
    change ‖q-w‖<_
    linarith only [u,low.2,hle,bounds.2,far,ap,aR]
  obtain ⟨F,inv,base,law⟩:=chart ws nz flat q qr close low.1
    (low.2.trans_le (mul_le_mul (εsmall.trans (min_le_left _ _)) proj (norm_nonneg _) ep.le))
  let V:=ball (P (q-w)) r
  have inc:V⊆ball (P (q-w)) (c*dist q w):=ball_subset_ball ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (bounds.1.trans proj) cp.le))
  let i:=fun b:V=>(⟨b.val,inc b.property⟩:ball (P (q-w)) (c*dist q w))
  let G:C(V,E3):=⟨F ∘ i,F.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  let o:V:=⟨P (q-w),mem_ball_self rp⟩
  have at0:G o=q:=base (i o) rfl
  have same:D.atlas.leaf q=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) ql
  have projG(b:V):P (G b-w)=b.val:=inv (i b)
  have member(b:V):G b∈D.atlas.leaf x:=same ▸ (law (i b)).1
  have rad(b:V):‖b.val‖∈Ioo (0:ℝ) (2*R):=by
    have l:=norm_sub_norm_le (P (q-w)) b.val
    rw [←dist_eq_norm,dist_comm] at l
    have u:=norm_sub_norm_le b.val (P (q-w))
    rw [←dist_eq_norm] at u
    have d:=mem_ball.mp b.property
    have a2:r≤a/2:=min_le_right _ _
    exact ⟨by linarith only [d,a2,l,bounds.1,ap],by linarith only [d,a2,u,bounds.2,aR,ap]⟩
  let f:=fun b:V=>h (G b)-ε*‖b.val‖
  have fc:Continuous f:=(G.continuous.sub continuous_const |>.inner continuous_const).sub (continuous_const.mul continuous_subtype_val.norm)
  have start:f o<0:=by change h (G o)-ε*‖P (q-w)‖<0;rw [at0];exact sub_neg.mpr low.2
  let _:PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  have negative(b:V):f b<0:=by
    by_contra! contra
    obtain ⟨z,eq⟩:=intermediate_value_univ o b fc (show (0:ℝ)∈Icc (f o) (f b) from ⟨start.le,contra⟩)
    have e:h (G z)=ε*‖P (G z-w)‖:=by rw [projG];exact sub_eq_zero.mp eq
    exact no _ (member z) (projG z ▸ rad z) e
  refine ⟨G,fun b eq=>base (i b) eq,?_⟩
  intro b
  have pp:0<h (G b):=(half_pos low.1).trans_le (law (i b)).2.2.1
  exact ⟨member b,projG b,⟨pp,sub_neg.mp (negative b)⟩,fun v hv=>((law (i b)).2.2.2.2 v hv).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_the_absence_of_a_cone_wall_contact_all_true_low_same_leaf_sections_continue_in_the_shallow_cone_with_one_uniform_radius_over_each_compact_annulus
