import TwoAxisHelicoid.PaperEveryNoncentralAffineGapLeafOfAnOrdinaryUnmarkedBlowdownHasAGenuineOrderedExteriorQuadrantWithFiniteRecurrentPhysicalCompanion
import TwoAxisHelicoid.PaperTrueShallowLogarithmicSectionsOfAnyRecenteredEndAreAnalyticMinimalGraphsWithRelativeHeightGradientControlAndTheirOrderedTurnSeparationHasThreeQuarterSlopeDecay
import TwoAxisHelicoid.PaperNoActualPhysicalGraphOnAnArbitraryTranslatedEmbeddedHarmonicDiskWithOnlyOneOrderedHeightJetCanHaveEvenOneFiniteRecurrentConjugateValueOnItsMarkedTurns
import TwoAxisHelicoid.PaperInAnyEmbeddedHarmonicDiskAMarkedReturnOfItsTrueHorizontalCircleWithHeightTendingToTheObservationPlaneRetainsItsPhysicalConjugateClusterAtEveryBoundedLogarithmicDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
set_option maxHeartbeats 1800000
theorem in_the_true_relative_coordinates_at_any_noncentral_flat_face_an_actual_positive_regular_leaf_cannot_lie_in_an_open_height_gap {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}{c:ℝ}
    (flat:D.flatPlane n 0)(frame:D.center=c • n)(nc:c≠0)
    (xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬D.flatPlane n b):False:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let H:=innerSL ℝ n
  let P:=concentrationPlaneProjection flat.1
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  have orig(q:E3):inner ℝ q n=innerSL ℝ n q:=act q
  have nf:=gap _ ⟨xp,le_rfl⟩
  obtain ⟨L,lp,B,bp,d,dp,extend⟩:=D.any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation flat normal
  obtain ⟨B₁,_,d₁,d₁p,K,kp,jet₁⟩:=D.every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height flat normal
  let δ:=min d d₁/2
  have mp:=lt_min dp d₁p
  have ep:0<δ:=half_pos mp
  have small:δ < min d d₁:=half_lt_self mp
  obtain ⟨W,F,φ,emb,ran,geo,af,rep,_,spiral⟩:=D.on_any_noncentral_affine_gap_leaf_the_true_embedded_harmonic_disk_carries_a_coherent_recurrent_quadrant_in_its_recentered_exterior_coordinates flat normal frame nc xr xp gap
  obtain ⟨R,far,k,ak,Y,C,_,land,_,null,graph,b,r,rb,rec⟩:=spiral (max B B₁) δ ep
  have rp:0<R:=(le_max_right _ _).trans_lt far
  have br:B<R:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt far
  have br₁:B₁<R:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt far
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith only [ak]
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  obtain ⟨E,ce,ef⟩:=extend x xr nf br ⟨ep,small.trans_le (min_le_left _ _)⟩ kn per Y land (by
    intro z zr zi
    obtain ⟨p,a,b,c,_⟩:=graph z zr zi
    simpa only [act] using And.intro p (And.intro a (And.intro b c.le)))
  let U:=primarySignedAngularDomain L k
  have region(z:ℂ)(hz:z∈U):E z∈D.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ inner ℝ (E z) n ∈ Ioc (0:ℝ) (δ*R*Real.exp ((5/8:ℝ)*z.re)):=by
    obtain ⟨member,proj,h,_,_⟩:=ef z hz
    exact ⟨member,proj,by simpa only [show (5/8:ℝ)*z.re=5*z.re/8 by ring] using h⟩
  obtain ⟨X,K₂,k₂,jet₂⟩:=D.every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius flat normal rp ep (show (5/8:ℝ)<1 by norm_num)
  have land':∀z,Y z∈range (fun w:complexUnitDisk=>W (w:ℂ)):=by rwa [ran]
  obtain ⟨j,jm,lim⟩:=rec b (mem_ball_self rb)
  have base(z:ℂ)(zr:0<z.re)(zi:0<z.im/k):
      P (Y z)=Complex.exp z*(R:ℂ) ∧ 0≤H (Y z) ∧ ContDiffAt ℝ ∞ (H ∘ Y) z ∧ ∀v:ℂ,|fderiv ℝ (H ∘ Y) z v|≤K*H (Y z)*‖v‖:=by
    obtain ⟨proj,nextpos,lt,low,_⟩:=graph z zr.le zi.le
    have wide:R*Real.exp z.re≤‖Y z‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      rw [show concentrationPlaneProjection flat.1 (Y z)=_ from proj,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
    have large:R≤R*Real.exp z.re:=le_mul_of_one_le_right rp.le (Real.one_le_exp zr.le)
    have pos:=nextpos.trans lt
    have thin:H (Y z)<d₁*‖Y z‖:=low.trans_le (calc
      δ*R*Real.exp (z.re/2) ≤ δ*R*Real.exp z.re:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [zr])) (mul_nonneg ep.le rp.le)
      _=δ*(R*Real.exp z.re):=by ring
      _≤d₁*‖Y z‖:=mul_le_mul (small.trans_le (min_le_right _ _)).le wide (mul_nonneg rp.le (Real.exp_pos _).le) d₁p.le)
    have near:∀ᶠ t in 𝓝 z,P (Y t)=Complex.exp t*(R:ℂ):=by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds zr,(isOpen_lt continuous_const (continuous_im.div_const k)).mem_nhds zi] with t ht hu
      exact (graph t ht.le hu.le).1
    obtain ⟨sm,_,_,grad⟩:=jet₁ x xr (act x ▸ nf) Y land (R:ℂ) (by exact_mod_cast rp.ne') z (br₁.trans_le (large.trans wide)) ⟨pos,thin⟩ near
    exact ⟨proj,pos.le,H.contDiff.contDiffAt.comp z sm.contDiffAt,grad⟩
  apply any_actual_sublinear_ordered_logarithmic_height_in_a_genuine_embedded_harmonic_disk_already_excludes_finite_physical_companion_recurrence_from_the_single_unshifted_jet_without_separation_pair_inputs flat.1 W E Y φ F (ε:=δ) (X:=X) (K:=K₂) (zero_lt_one.trans_le lp) rp ak k₂.le emb geo af rep ce
  · intro z hz
    obtain ⟨m,p,h,_,_⟩:=ef z hz
    exact ⟨ran.symm ▸ m,p,by simpa only [orig] using h⟩
  · intro z hz
    simpa only [orig] using (ef z hz).2.2.2.2
  · intro z hz deep
    obtain ⟨smooth,zero,grad⟩:=jet₂ x xr nf (primarySignedAngularDomain_open L k) E ce region z hz deep
    simpa only [orig] using And.intro (smooth.contDiffAt (n:=∞)) (And.intro zero grad)
  · exact fun z hz=>(ef z hz).2.2.2.1
  · refine ⟨j,b,jm,?_⟩
    intro M u t bounds
    exact the_actual_conjugate_cluster_at_the_marked_circle_of_an_arbitrary_embedded_harmonic_disk_persists_at_all_bounded_radial_and_angular_displacements_on_the_same_return_subsequence flat.1 W Y φ F rp kn kp.le emb geo af rep land' base j jm b (null.comp jm.tendsto_atTop) lim u t bounds
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.in_the_true_relative_coordinates_at_any_noncentral_flat_face_an_actual_positive_regular_leaf_cannot_lie_in_an_open_height_gap
