import TwoAxisHelicoid.PaperOppositeOrientationPersistsOnAWholeGenuineMacroscopicInterleavingSheetOfACapturedOriginalCurvatureCore
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
/-- The marked curvature core of an arbitrary original end produces a
pair of strictly oppositely oriented material graphs on a macroscopic
multi-turn strip and short physical paths to the two actual anchors. -/
theorem every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation :
    ∃ ε₀>0, ∀ {N:ℕ}{ε:ℝ},24≤N → 0<ε → ε≤1/1000 → ε≤ε₀ → 2*Real.pi*(N:ℝ)*ε≤1/100 →
    ∃ C₁ C₂ C₃ U J:ℝ,1≤C₁ ∧ 8≤C₂ ∧ 0<C₃ ∧ 0<U ∧ 0<J ∧
    ∀s:PaperSurface,∃B>0,∀ν:E3→E3,IsGeometricUnitNormalField s.image ν →
    ∀a>0,∀R>0,∀q:s.carrier,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • s.position w
    let κ:=surfaceCurvatureScale Y
    let c:=κ q
    let ℓ:=C₁/c
    a*B+5*R+J/c ≤ ‖X q‖ → 0<c → 8*C₂*100*ℓ<R → U/c<R →
    (∀w:s.carrier,HasShortPhysicalPath X q w ((U+1)/c) → κ w≤2*c) →
    ∃pair:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ (R/(2*C₂)) N ε,
      HasShortPhysicalPath X q pair.anchor (U/c) := by
  classical
  obtain ⟨C_min,ε₀,min8,smallpos,second⟩ := universal_controls_for_transversality_and_all_components_in_the_full_material_gap_between_arbitrary_genuine_disk_turns
  refine ⟨ε₀,smallpos,?_⟩
  intro N ε turns slope small allowed prod
  obtain ⟨C₁,C₂,C₃,c1,cmin,c3,produce⟩ := thin_slab_thm_II_2_2_data_of_propIII11 cm1_prop_III_1_1 N ε C_min (by omega) slope small min8
  have c2:=min8.trans cmin
  have c1p:=zero_lt_one.trans_le c1
  obtain ⟨C,J,cp,jp,access⟩ := all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths (6*C₁) (by positivity)
  let U:=max C (9*C₁)
  have cu : C ≤ U := le_max_left _ _
  have c1u : 9*C₁ ≤ U := le_max_right _ _
  refine ⟨C₁,C₂,C₃,U,J,c1,c2,c3,cp.trans_le cu,jp,?_⟩
  intro s
  obtain ⟨B₁,b1,disks⟩ := paper_dilated_centered_disks s
  obtain ⟨B₂,b2,all⟩ := access s
  refine ⟨max B₁ B₂,b1.trans_le (le_max_left _ _),?_⟩
  intro ν normal a ap R rp q X Y κ c ℓ far kp fits extra bound
  let Z:=fun p:s.carrier=>Y p-Y q
  let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
  have f₁:=mul_le_mul_of_nonneg_left (le_max_left B₁ B₂) ap.le
  have f₂:=mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) ap.le
  have room₁ : a*B₁+5*R ≤ ‖X q‖ := by linarith only [far,f₁,div_pos jp kp]
  have room₂ : a*B₂+J/c ≤ ‖X q‖ := by linarith only [far,f₂,rp]
  obtain ⟨t,window,pin,d,_⟩ := disks a ap R rp q room₁
  let V:=connectedComponentIn (X ⁻¹' ball (X q) t) q
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have disk:ThinSlabVerticalDisk s.carrier Z V (t/2) 2:=d
  have pin':q∈V:=pin
  have reg(u:s.carrier):RegularImmersionChart Y (chartAt ℂ u):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts u) ap 0
  have minimal(u:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ u).symm) ((chartAt ℂ u) u)=0:=by
    simpa only [Y,comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal u)
  have cur(w:s.carrier):surfaceCurvatureScale Z w=κ w:=surfaceCurvatureScale_sub reg minimal q w
  have center:Z q=0:=sub_self _
  have eq(w:s.carrier):(coordinateToEuclidean ∘ Z) w=X w-X q:=by
    simp only [X,Y,Z,comp_apply,map_sub,map_smul]
  have fwd{p w:s.carrier}{u:ℝ}(path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) p w u):HasShortPhysicalPath X p w u:=by
    simpa only [one_mul] using path.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [eq,eq,dist_sub_right,one_mul])
  have pos:0<ℓ:=div_pos (zero_lt_one.trans_le c1) kp
  have k:surfaceCurvatureScale Z q=C₁/ℓ:=by rw [cur];dsimp [ℓ];field_simp; rfl
  have room:dist (coordinateToEuclidean (Z q)) 0+R<2*(t/2):=by rw [center,map_zero,dist_self,zero_add];linarith [window.1]
  have control (w:s.carrier) (path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) q w (9*ℓ)) :
      surfaceCurvatureScale Z w ≤ 2*surfaceCurvatureScale Z q := by
    rw [cur,cur]
    apply bound w
    apply (fwd path).mono
    change 9*(C₁/c) ≤ (U+1)/c
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [c1u]) kp.le
  have hpair : ThinSlabPairIII11 disk C₁ 8 q ℓ :=
    ⟨pin',pos,k,fun w close => control w (thin_slab_intrinsic_distance_gives_a_short_original_physical_path disk (by positivity)
      (close.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<9*ℓ)).mpr (by linarith))))⟩
  have gfit : 4*C₂*ℓ<R := by nlinarith only [fits,mul_pos (by linarith:0<C₂) pos]
  obtain ⟨g⟩ := produce s.carrier Z V (t/2) 2 disk q ℓ R hpair rp room gfit
  obtain ⟨band⟩:=second disk hpair rp room turns slope small allowed prod cmin fits g
  have c2p:0<C₂:=by linarith
  have mac:ℓ<(7/12:ℝ)*(R/(2*C₂)):=by
    have eq:(7/12:ℝ)*(R/(2*C₂))=((7/12:ℝ)*R)/(2*C₂):=by ring
    rw [eq,lt_div_iff₀ (by positivity:0<2*C₂)]
    nlinarith only [fits,mul_pos c2p pos]
  have slopeTotal:ε*(2*Real.pi*(N:ℝ)+1)≤1:=by nlinarith only [prod,small]
  have capture (w:s.carrier)(close:dist (X w) (X q)<6*ℓ):HasShortPhysicalPath X q w (U/c):=by
    have here : dist (X w) (X q)<6*C₁/c:=by simpa only [ℓ,mul_div_assoc] using close
    have h:=all a ap q kp room₂ (fun u path=>bound u (path.mono (div_le_div_of_nonneg_right (by linarith only [cu]) kp.le))) w here
    exact h.1.mono (div_le_div_of_nonneg_right cu kp.le)
  obtain ⟨pair⟩:=a_true_original_curvature_core_capturing_its_nearby_sheets_has_a_genuine_oppositely_oriented_macroscopic_sheet s normal ap q pos turns slope.le (by linarith only [small]) slopeTotal mac disk g band
    (fun w h=>a_short_original_material_path_stays_in_the_true_centered_ball_component (capture w h) (extra.trans (by linarith only [window.1,rp])))
  exact ⟨pair,capture _ pair.anchorDistance⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation

