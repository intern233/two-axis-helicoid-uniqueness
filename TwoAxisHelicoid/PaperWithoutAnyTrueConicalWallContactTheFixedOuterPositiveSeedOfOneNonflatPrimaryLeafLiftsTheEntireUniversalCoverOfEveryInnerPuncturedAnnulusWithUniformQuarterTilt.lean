import TwoAxisHelicoid.PaperWithoutATrueConicalWallContactAllShallowSameLeafProjectionSectionsNearTheNonzeroSingularityContinueAcrossEachCompactPuncturedAnnulusWithOneUniformRadius
import TwoAxisHelicoid.PaperUniformLocalTrueSectionsOnACompactProjectionWindowLiftAnyJointContinuousPathFamilyFromOneSeedThroughoutTheWindowWithoutAStartingHeightLoss
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem if_a_true_low_primary_leaf_has_no_conical_wall_contact_then_one_fixed_outer_seed_lifts_the_entire_infinite_angular_cover_of_every_inner_annulus_without_a_scale_dependent_height_assumption
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀ε>0,ε≤η → ∀a R:ℝ,0<a → a≤R →
      ∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      R<‖w‖/32 → ∀x:E3,∀xr:x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      (∀v∈D.atlas.leaf x,‖P (v-w)‖∈Ioo (0:ℝ) (2*R) → H v≠ε*‖P (v-w)‖) →
      ∀b:ℂ,b.re∈Icc (Real.log a) (Real.log R) → P (x-w)=Complex.exp b →
      H x∈Ioo (0:ℝ) (ε*‖P (x-w)‖) →
      letI:=D.atlas.intrinsicLeafTopology xr
      let Ω:={z:ℂ|z.re∈Icc (Real.log a) (Real.log R)}
      ∃G:C(Ω,IntrinsicBlowdownLeaf D.atlas x),(∀z:Ω,z.val=b → (G z).position=x) ∧
        ∀z:Ω,P ((G z).position-w)=Complex.exp z.val ∧ H (G z).position∈Ioo (0:ℝ) (ε*‖Complex.exp z.val‖) ∧
          ∀v∈D.atlas.tangentPlane (G z).position,|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  classical
  obtain ⟨η,ep,graphs⟩:=in_the_absence_of_a_cone_wall_contact_all_true_low_same_leaf_sections_continue_in_the_shallow_cone_with_one_uniform_radius_over_each_compact_annulus D
  refine ⟨η,ep,?_⟩
  intro ε εp εs a R ap ar n w ws nz plane flat P H far x xr gap absence b bnd pr low
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  let _:=D.atlas.intrinsicLeaf_hausdorff xr
  intro Ω
  obtain ⟨r,rp,graph⟩:=graphs ε εp εs a R ap ar
  have atw:IsFlatBlowdownPlane D.atlas n (inner ℝ w n):=plane ▸ flat
  let M:=IntrinsicBlowdownLeaf D.atlas x
  let X:=fun p:M=>p.position
  let π:=fun p:M=>P (X p-w)
  let K:={z:ℂ|‖z‖∈Icc a R}
  let B:={p:M|H (X p)∈Ioo (0:ℝ) (ε*‖π p‖) ∧ ∀v∈D.atlas.tangentPlane (X p),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4}
  let y:M:=⟨x,D.atlas.mem_leaf_self _⟩
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  have one(q:M)(qh:H (X q)∈Ioo (0:ℝ) (ε*‖π q‖))(qk:π q∈K):
      ∃F:C(ball (π q) r,M),(∀b,π (F b)=b.val) ∧ (∀b,b.val=π q → F b=q) ∧ ∀b,F b∈B:=by
    obtain ⟨F,cen,all⟩:=graph ws nz atw far x (X q) q.mem_leaf (D.atlas.leaf_subset_regular xr q.mem_leaf) absence qk qh
    let f:C(ball (π q) r,M):=⟨fun b=>⟨F b,(all b).1⟩,emb.continuous_iff.mpr F.continuous⟩
    refine ⟨f,fun b=>(all b).2.1,fun b e=>IntrinsicBlowdownLeaf.ext (cen b e),?_⟩
    intro z
    have h:=all z
    refine ⟨?_,h.2.2.2⟩
    change H (F z)∈Ioo 0 (ε*‖P (F z-w)‖)
    rw [h.2.1];exact h.2.2.1
  have radius(z:ℂ)(zr:z.re∈Icc (Real.log a) (Real.log R)):Complex.exp z∈K:=by
    change ‖Complex.exp z‖∈Icc a R
    rw [Complex.norm_exp]
    have p:0<R:=ap.trans_le ar
    exact ⟨(Real.exp_log ap) ▸ Real.exp_le_exp.mpr zr.1,(Real.exp_log p) ▸ Real.exp_le_exp.mpr zr.2⟩
  have yk:π y∈K:=by change P (x-w)∈K;rw [pr];exact radius b bnd
  obtain ⟨seed,_,atseed,safe⟩:=one y low yk
  let origin:ball (π y) r:=⟨_,mem_ball_self rp⟩
  have yb:y∈B:=atseed origin rfl ▸ safe origin
  let F:=fun t:unitInterval=>fun z:Ω=>((1-(t.val:ℂ))*b+(t.val:ℂ)*z.val)
  let β:C(unitInterval×Ω,ℂ):=⟨fun p=>Complex.exp (F p.1 p.2),by dsimp only [F];fun_prop⟩
  have values(t:unitInterval)(z:Ω):β (t,z)∈K:=by
    apply radius
    have arg:(F t z).re=(1-t.val)*b.re+t.val*z.val.re:=by simp [F,mul_re]
    rw [arg]
    have p:=t.property
    have h:=z.property
    change z.val.re∈Icc (Real.log a) (Real.log R) at h
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left bnd.1 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left h.1 p.1],by nlinarith only [mul_le_mul_of_nonneg_left bnd.2 (sub_nonneg.mpr p.2),mul_le_mul_of_nonneg_left h.2 p.1]⟩
  have starts(z:Ω):β (0,z)=π y:=by
    change Complex.exp (F 0 z)=P (x-w)
    simpa [F] using pr.symm
  obtain ⟨g,_,station,all⟩:=uniform_local_right_inverses_through_all_admissible_points_over_a_fixed_window_lift_every_continuous_family_of_paths_in_that_window_from_the_same_seed π rp (fun q qb qk=>by
    obtain ⟨f,i,c,h⟩:=one q qb.1 qk
    exact ⟨f,i,c,fun z _=>h z⟩) β y yb starts values
  let G:C(Ω,M):=⟨fun z=>g (1,z),g.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨G,?_,?_⟩
  · intro z eq
    have ss:∀t,β (t,z)=π y:=by
      intro t
      change Complex.exp (F t z)=P (x-w)
      rw [pr]
      apply congrArg Complex.exp
      dsimp only [F];rw [eq];ring
    exact congrArg X (station z ss 1)
  · intro z
    have v:=all 1 z
    have eq:π (G z)=Complex.exp z.val:=by simpa [G,β,F] using v.2
    exact ⟨eq,eq ▸ v.1.1,v.1.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_a_true_low_primary_leaf_has_no_conical_wall_contact_then_one_fixed_outer_seed_lifts_the_entire_infinite_angular_cover_of_every_inner_annulus_without_a_scale_dependent_height_assumption
