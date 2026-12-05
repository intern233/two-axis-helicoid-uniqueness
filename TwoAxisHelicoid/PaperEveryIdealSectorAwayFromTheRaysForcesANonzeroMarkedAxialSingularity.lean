import TwoAxisHelicoid.PaperAllNonaxialIdealLabelsOffTheEquatorOccurAtTrueSingularAxisPoints
import TwoAxisHelicoid.PaperTiltedOriginalSequencesGenerateOneMarkedRawBlowdown
import TwoAxisHelicoid.PaperDenseIdealLabelsHaveDefiniteNonEquatorialDirectionsAndActualTilt
import TwoAxisHelicoid.PaperOriginalSignedOpenArcsControlActualPositiveHeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every ideal open sector avoiding the two distinguished axial endpoints
supplies a nonzero curvature singularity on some actual blowdown. The
same ideal label is realized at that axial singularity and by a marked
direction with nonpolar limiting normal in the same open halfspace. -/
theorem no_fill_every_ideal_sector_away_from_ray_ends_produces_nonzero_axial_curvature_concentration
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    ∀W:Set (RoundEndIdealCircle r),IsOpen W → W.Nonempty → u∉W → v∉W →
    ∃w∈W,∃y b:E3,‖y‖=1 ∧ ‖b‖=1 ∧ inner ℝ y m≠0 ∧ b≠m ∧ b≠ -m ∧
      ∃(a:ℕ→ℝ)(P L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s a l P L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈P ∧
    (∀ z∈P,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉P,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧
      let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
      (w:ℂ)∈F y ∧ (y∉P → ¬IsFlatBlowdownPlane A m (inner ℝ y m)) ∧
      ∃t:ℝ,t≠0 ∧ t • m∈P ∧ (w:ℂ)∈F (t • m) ∧ 0<t*inner ℝ y m ∧ 0≤t*g w := by
  let _:=S
  obtain ⟨m,g,u,v,axis,gc,gu,gv,transfer⟩:=no_fill_every_non_ray_ideal_label_off_equator_occurs_at_a_true_signed_axis_singularity
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have eq(η:ℝ)(ep:0<η):∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
      ‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η:=by
    obtain ⟨δ,dp,B,bp,cc⟩:=regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s un orth (m:=m) (by
      intro a pos sh
      obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
      have shrink:=sh.comp inc.tendsto_atTop
      have flat:=(transfer (a ∘ k) shrink finer A org blow reg hits outside).1
      exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,flat,
        two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hS no horizontal vertical finer shrink A blow reg hits outside flat⟩) ep
    exact ⟨δ,dp,B,bp,fun q far low=>(cc q far low).2⟩
  have coord:∃k:Fin 3,m=EuclideanSpace.single k 1:=by
    rcases axis with ex|ez
    · refine ⟨0,ex.trans ?_⟩
      apply PiLp.ext;intro i;fin_cases i <;> simp [e1,coordinateToEuclidean]
    · refine ⟨2,ez.trans ?_⟩
      apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean]
  obtain ⟨k,hk⟩:=coord
  have excursions:=actual_ideal_arcs_have_simultaneous_spatial_and_Gauss_excursions s hs normal hS j jp d rp rr atlas core target cofinal k (by rw [←hk];exact eq)
  rw [←hk] at excursions
  have all:=cofinal_arc_excursions_give_joint_ideal_spatial_and_normal_limits X (d ∘ j) N m (j ⁻¹' d.source)
    (fun p=>normal.unit _ (by change coordinateToEuclidean (s.position p)∈M;rw [←jp p];exact (j p).property)) (fun p h=>(Set.ext_iff.mp target _ |>.mp (d.map_source h)).1) excursions
  refine ⟨m,g,u,v,axis,gc,gu,gv,?_⟩
  intro W openW nonemptyW nu nv
  obtain ⟨base,inW⟩:=nonemptyW
  obtain ⟨V,oV,WV⟩:=isOpen_induced_iff.mp openW
  have baseV:(base:ℂ)∈V:=by have membership:=inW; rw [←WV] at membership;exact membership
  obtain ⟨z,zV,rz,y,b,yu,bu,yn,bn,bn',q,src,ang,far,dir,gauss⟩:=all base base.property V (oV.mem_nhds baseV)
  let w:RoundEndIdealCircle r:=⟨z,rz⟩
  have wp:w∈W:=by rw [←WV]; exact zV
  obtain ⟨φ,a,P,L,l,A,_,sh,finer,org,blow,reg,hits,outside,_,wy,_,_,nonflat⟩:=actual_marked_escaping_sequence_gives_raw_atlas_with_all_three_limits
    s hs normal (d ∘ j) q ang far dir gauss bn bn'
  have move:=(transfer a sh finer A org blow reg hits outside).2.2 y w wy
  refine ⟨w,wp,y,b,yu,bu,yn,bn,bn',a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,wy,nonflat,?_⟩
  rcases lt_or_gt_of_ne yn with neg|pos
  · obtain ⟨t,tp,p,hit,sign⟩:=move.2 neg (fun same=>nv (same ▸ wp))
    exact ⟨-t,neg_ne_zero.mpr tp.ne',p,hit,mul_pos_of_neg_of_neg (neg_lt_zero.mpr tp) neg,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr tp.le) sign⟩
  · obtain ⟨t,tp,p,hit,sign⟩:=move.1 pos (fun same=>nu (same ▸ wp))
    exact ⟨t,tp.ne',p,hit,mul_pos tp pos,mul_nonneg tp.le sign⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_ideal_sector_away_from_ray_ends_produces_nonzero_axial_curvature_concentration
