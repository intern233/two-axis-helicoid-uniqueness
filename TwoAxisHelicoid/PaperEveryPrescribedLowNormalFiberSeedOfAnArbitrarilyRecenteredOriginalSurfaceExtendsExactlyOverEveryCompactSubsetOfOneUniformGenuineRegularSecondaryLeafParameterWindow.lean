import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
import TwoAxisHelicoid.PaperEveryNearSeedFromTheOriginalMaterialInOneCompactPartOfAConnectedRegularSecondaryLeafTrackHasItsSameClippedPhysicalComponentArbitrarilyDenseThroughoutAnyOtherCompactPart
import TwoAxisHelicoid.PaperRetainedNormalSection
import TwoAxisHelicoid.PaperSmoothPhysicalChartNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace
/-- Every sufficiently low prescribed normal-fiber seed on the original
surface extends over the entire compact parameter test set on a single
genuine material sheet. The window is independent of the height accuracy. -/
theorem RegularCenteredMaterialTrack.every_low_original_seed_extends_to_an_exact_normal_section_over_each_compact_subset_of_one_uniform_local_parameter_window
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(op:IsOpen Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    ∀z∈Ω,∃U:Set ℂ,IsOpen U ∧ z∈U ∧ U⊆Ω ∧ ∀K:Set ℂ,IsCompact K → K⊆U →
      ∀ε>0,∃δ>0,∀ᶠ i in (l:Filter ℕ),∀w∈K,∀p:s.carrier,∀t:ℝ,|t|<δ → Z i p=X w+t • V w →
        ∃u:ℂ→ℝ,∃f:ℂ→s.carrier,ContinuousOn u K ∧ ContinuousOn f K ∧ u w=t ∧ f w=p ∧
          ∀v∈K,|u v|<ε ∧ Z i (f v)=X v+u v • V v := by
  intro Z X V z iz
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  have cx(w:ℂ)(iw:w∈Ω):ContinuousAt X w:=coordinateToEuclidean.continuous.continuousAt.comp (geom w iw).1.continuousAt
  have cv(w:ℂ)(iw:w∈Ω):ContinuousAt V w:=(smooth_actual_chart_unit_normal (geom w iw).1 (geom w iw).2).continuousAt
  have unit(w:ℂ)(iw:w∈Ω):‖V w‖=1:=euclideanUnitChartNormal_unit (geom w iw).2
  obtain ⟨_,one,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨B,D,ρ,dp,rp,disks⟩:=every_near_original_seed_in_a_regular_centered_observation_window_has_its_entire_clipped_component_trapped_in_the_inner_eighth_of_its_own_uniform_tangent_graph bp normal (X z) (track.curvature z iz)
  obtain ⟨σ,sp,angles⟩:=track.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal finer bp normal iz (geom z iz).1 (geom z iz).2 (1/16) (by norm_num)
  let k:=min ρ σ
  have kp:0<k:=lt_min rp sp
  obtain ⟨j,jp,loc⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds iz) (inter_mem
    ((cx z iz).preimage_mem_nhds (ball_mem_nhds (X z) (half_pos kp)))
    ((cv z iz).preimage_mem_nhds (ball_mem_nhds (V z) (show (0:ℝ)<1/16 by norm_num)))))
  let U:=ball z j
  have sub:U⊆Ω:=fun _ hw=>(loc hw).1
  let A:=fun w:U=>X w
  have cont:Continuous A:=continuousOn_iff_continuous_domRestrict.mp (fun w iw=>(cx w (sub iw)).continuousWithinAt)
  have inside(w:U):A w∈ball (X z) (2*ρ):=mem_ball.mpr ((mem_ball.mp (loc w.property).2.1).trans_le (by dsimp only [k];linarith [min_le_left ρ σ]))
  let _ : PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (convex_ball z j).isPreconnected
  have germs(w:U):∃Q:CenteredOriginalLimitDisk s q b l,∃v∈ball (0:ℂ) Q.radius,coordinateToEuclidean (Q.position v)=A w ∧ Filter.map A (𝓝 w)≤Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 v):=by
    obtain ⟨Q,v,iv,eq,h⟩:=track.germ w (sub w.property)
    exact ⟨Q,v,iv,eq,(by rw [show A=X ∘ Subtype.val from rfl,←Filter.map_map];exact (Filter.map_mono (show Tendsto Subtype.val (𝓝 w) (𝓝 (w:ℂ)) from continuous_subtype_val.continuousAt)).trans h)⟩
  refine ⟨U,isOpen_ball,mem_ball_self jp,sub,?_⟩
  intro K ck ku ε ep
  let ℎ:=min (D/4) (ε/2)
  have hp:0<ℎ:=lt_min (by positivity) (by positivity)
  have hr:ℎ<D/2:=(min_le_left _ _).trans_lt (by linarith)
  have he:ℎ<ε:=(min_le_right _ _).trans_lt (half_lt_self ep)
  have cc:ContinuousOn X K:=fun w iw=>(cx w (sub (ku iw))).continuousWithinAt
  have vk:ContinuousOn V K:=fun w iw=>(cv w (sub (ku iw))).continuousWithinAt
  have compact:=ck.image_of_continuousOn cc
  have ran:X '' K⊆range A:=by rintro _ ⟨v,iv,rfl⟩;exact ⟨⟨v,ku iv⟩,rfl⟩
  obtain ⟨η,yp,reach⟩:=every_material_component_through_a_near_seed_of_one_compact_part_of_a_regular_secondary_leaf_track_simultaneously_approaches_every_point_of_another_compact_part finer bp isOpen_ball A cont inside germs (fun w=>track.curvature w (sub w.property)) _ _ compact ran compact ran (ℎ/16) (by positivity)
  let δ:=min η (min (k/2) ℎ)
  have δp:0<δ:=lt_min yp (lt_min (half_pos kp) hp)
  refine ⟨δ,δp,?_⟩
  filter_upwards [disks,angles,reach] with i graph angle row w iw p t small mark
  have gap:dist (Z i p) (X w)=|t|:=by rw [mark,dist_eq_norm,show X w+t • V w-X w=t • V w by abel,norm_smul,unit w (sub (ku iw)),mul_one,Real.norm_eq_abs]
  have pk:dist (Z i p) (X z)<k:=(dist_triangle _ (X w) _).trans_lt (by rw [gap];have a:=mem_ball.mp (loc (ku iw)).2.1;change dist (X w) (X z)<k/2 at a;linarith [small.trans_le ((min_le_right η _).trans (min_le_left (k/2) ℎ))])
  obtain ⟨G,trap⟩:=graph p (pk.trans_le (min_le_left _ _))
  let c:=b i • coordinateToEuclidean (s.position (q i))
  let Y:=fun p:s.carrier=>b i • s.position p
  have shift(v:s.carrier):coordinateToEuclidean (Y v)=Z i v+c:=by
    dsimp only [Z,c,Y,centeredCurvatureDilation];rw [map_smul,map_smul,map_sub,smul_sub,sub_add_cancel]
  have hit(v:ℂ)(iv:v∈K):∃k'∈G.parameter '' ball 0 (D/8),dist (coordinateToEuclidean (Y k')) (X v+c)<ℎ/16:=by
    obtain ⟨m,hm,md⟩:=row (X w) ⟨w,iw,rfl⟩ p (gap ▸ small.trans_le (min_le_left _ _)) (X v) ⟨v,iv,rfl⟩
    exact ⟨m,trap hm,by simpa only [shift,dist_add_right] using md⟩
  obtain ⟨u,f,cu,cf,sec⟩:=retained_hits_give_exact_normal_section G (one p) ck hp hr (fun v=>X v+c) V (cc.add continuousOn_const) vk
    (angle p (pk.trans_le (min_le_right _ _))) (fun v iv=>by simpa only [←dist_eq_norm] using mem_ball.mp (loc (ku iv)).2.2) hit
  have pg:p∈G.parameter '' ball 0 D:=⟨0,mem_ball_self dp,G.center⟩
  obtain ⟨ut,fw⟩:=(sec w iw).2.2.2 t (abs_le.mp (small.le.trans ((min_le_right _ _).trans (min_le_right _ _)))) p pg (by rw [shift,mark];abel)
  refine ⟨u,f,cu,cf,ut.symm,fw.symm,?_⟩
  intro v iv
  have vhit:Z i (f v)+c=X v+c+u v • V v:=by rw [←shift];exact (sec v iv).2.2.1
  exact ⟨(abs_le.mpr (sec v iv).1).trans_lt he,by rw [add_right_comm] at vhit;exact add_right_cancel vhit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.every_low_original_seed_extends_to_an_exact_normal_section_over_each_compact_subset_of_one_uniform_local_parameter_window
