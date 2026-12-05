import TwoAxisHelicoid.PaperEveryActualColumnHasOneSignedOddRankAndCalibratedArbitrarilyThinCMBandsSatisfyingTheInnerTwoValuedGraphAllRadialSlopeBoundsAndFullOriginalDiskExhaustion
import TwoAxisHelicoid.PaperEveryCalibratedTrueCMBandWithMoreThanOneIntermediateOriginalSheetHasBothADeepNorthernAndADeepSouthernMaterialPointOnOnePrescribedSphericalShellOfItsSameDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
theorem at_every_genuine_nonzero_spiral_column_either_the_actual_material_return_rank_is_one_or_every_prescribed_small_spherical_shell_contains_material_with_both_signs_of_proportional_height_in_the_same_near_core_disk
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {R:ℝ}(Rp:0<R)(Rs:R<‖z‖/16):
    ∃(b d e:ℝ)(j:ℕ),0<b ∧ b≤R ∧ 0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j) ∧
      (j=1 ∨ ∀ρ∈Ioc (0:ℝ) d,
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      ∀ᶠ i in (l:Filter ℕ),(∃p:s.carrier,dist (X i p) z<b) ∧
        ∀p:s.carrier,dist (X i p) z<b → ∃T∈Ioo (4*R) (5*R),
        let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
        p∈V ∧ ThinSlabVerticalDisk s.carrier (fun q=>a i • s.position q-a i • s.position p) V (T/2) 2 ∧
        (∀q:s.carrier,dist (X i q) z<b → q∈V) ∧ ∀σ:ℝ,(σ=1 ∨ σ= -1) → ∃q∈V,
          dist (X i q) z∈Ioo (7*ρ/4) (15*ρ/8) ∧ otherHalfLemmaBHMax ρ/8<σ*(inner ℝ (X i q) m-c)):=by
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨b,d,e,j,bp,br,dp,sg,odd,owner,cal⟩:=every_genuine_nonzero_column_has_exhaustive_colding_minicozzi_bands_on_one_actual_disk_with_the_required_calibrated_inner_two_valued_graph_radial_lipschitz_normals_and_outer_boundary_margin s normal finer shr A sing regular hits miss nz zs level flat Rp Rs
  refine ⟨b,d,e,j,bp,br,dp,sg,odd,owner,?_⟩
  by_cases simple:j=1
  · exact Or.inl simple
  right
  intro ρ hr X
  let H:=otherHalfLemmaBHMax ρ/2
  have Hp:0<H:=half_pos (otherHalfLemmaBHMax_pos hr.1)
  obtain ⟨lo,lp,_,inRad,hR,more⟩:=cal ρ hr H Hp le_rfl
  obtain ⟨μ,μp,_,μH,bands⟩:=more 1 zero_lt_one
  have m1:1≤j:=by obtain ⟨v,hv⟩:=odd;omega
  have en:e≠0:=by rcases sg with se|se <;> simp [se]
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1,one_pow]
  filter_upwards [bands] with i ready
  refine ⟨ready.1,?_⟩
  intro p near
  obtain ⟨T,Tlim,pin,disk,all,fence,u,g,sheets,two,main,middle,whole,lip,lipg,tilt⟩:=ready.2 p near
  let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
  let Y:=fun q:s.carrier=>signedTrueColumnCartesianFrame flat.1 e (X i q-z)
  refine ⟨T,Tlim,pin,disk,all,?_⟩
  obtain ⟨emb,reg,min,n,nc,units,vertical⟩:=the_actual_spatial_colding_minicozzi_column_frame_preserves_the_original_proper_minimal_immersion_and_transports_its_global_unit_normal_with_exact_signed_vertical_component s normal (A.positive i) flat.1 sg z
  have tr(q:s.carrier)(r:ℝ)(rr:r∈Icc lo (2*ρ))(φ h:ℝ)(hs:|h|<μ)(eq:Y q=otherHalfBandMap (r,φ,h)):n q 2≠0:=by
    intro zero
    rw [vertical] at zero
    have zn:inner ℝ (N (coordinateToEuclidean (s.position q))) m=0:=(mul_eq_zero.mp zero).resolve_left (neg_ne_zero.mpr en)
    rcases (tilt q r rr φ h hs eq).2 with up|down
    · have h:=abs_real_inner_le_norm (N (coordinateToEuclidean (s.position q))-m) m
      rw [inner_sub_left,zn,mm,flat.1,mul_one] at h
      have high : (1:ℝ)≤‖N (coordinateToEuclidean (s.position q))-m‖:=by simpa only [zero_sub,abs_neg,abs_one] using h
      exact high.not_gt (up.trans (by norm_num))
    · have h:=abs_real_inner_le_norm (N (coordinateToEuclidean (s.position q))+m) m
      rw [inner_add_left,zn,mm,flat.1,mul_one] at h
      have high : (1:ℝ)≤‖N (coordinateToEuclidean (s.position q))+m‖:=by simpa only [zero_add,abs_one] using h
      exact high.not_gt (down.trans (by norm_num))
  obtain ⟨K,Kboundary⟩:=disk.closedDisk
  obtain ⟨⟨q,qv,rad,deep⟩,⟨w,wv,rw',high⟩⟩:=every_calibrated_colding_minicozzi_band_with_multiple_interleaving_sheets_forces_on_the_same_spherical_shell_of_the_same_actual_disk_a_deep_southern_point_and_a_deep_northern_point Y emb (fun x y=>PathConnectedSpace.joined x y) reg min disk.openV K Kboundary lp hr.1 Hp le_rfl μp.le μH inRad hR fence m1 simple sheets two main middle (fun q _ h=>whole q h) lip lipg n nc units tr
  have size(x:s.carrier):‖coordinateToEuclidean (Y x)‖=dist (X i x) z:=by
    change ‖coordinateToEuclidean (signedTrueColumnCartesianFrame flat.1 e (X i x-z))‖=_
    rw [(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 sg).2.1,dist_eq_norm]
  rw [size] at rad rw'
  change -e*inner ℝ (X i q-z) m< -H/4 at deep
  change H/4< -e*inner ℝ (X i w-z) m at high
  rw [inner_sub_left,level] at deep high
  dsimp only [H] at deep high
  intro σ sign
  rcases sg with se|se <;> rcases sign with si|si <;> rw [se] at deep high <;> rw [si]
  · exact ⟨q,qv,rad,by linarith only [deep]⟩
  · exact ⟨w,wv,rw',by linarith only [high]⟩
  · exact ⟨w,wv,rw',by linarith only [high]⟩
  · exact ⟨q,qv,rad,by linarith only [deep]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_genuine_nonzero_spiral_column_either_the_actual_material_return_rank_is_one_or_every_prescribed_small_spherical_shell_contains_material_with_both_signs_of_proportional_height_in_the_same_near_core_disk
