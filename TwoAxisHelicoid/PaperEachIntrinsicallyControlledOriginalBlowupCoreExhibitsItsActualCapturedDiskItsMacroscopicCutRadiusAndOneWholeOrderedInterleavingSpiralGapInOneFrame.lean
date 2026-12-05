import TwoAxisHelicoid.PaperEveryActualControlledOriginalCurvatureCoreHasTwoStrictlyOppositelyOrientedMacroscopicInterleavingSheetsAndShortPathsToBoth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
structure OriginalCapturedSpiralGapWitness (s:PaperSurface)(a:ℝ)(q:s.carrier)(ℓ R:ℝ)(n:ℕ)(σ C₁ C₂ C₃:ℝ) where
  cut:ℝ
  radius:cut∈Ioo (4*R) (5*R)
  disk:ThinSlabVerticalDisk s.carrier (fun p=>a • s.position p-a • s.position q)
    (connectedComponentIn ((fun p=>a • coordinateToEuclidean (s.position p)) ⁻¹' ball (a • coordinateToEuclidean (s.position q)) cut) q) (cut/2) 2
  pointPair:ThinSlabPairIII11 disk C₁ 8 q ℓ
  graph:ThinSlabPairGraph disk q ℓ R n σ C₂ C₃
  band:GenuineOriginalTurnGapGeometry disk graph

theorem every_intrinsically_controlled_high_curvature_core_exhibits_the_actual_large_centered_cut_and_all_cm_data_for_one_genuine_macroscopic_spiral_gap:
    ∃ ε₀>0,∀{N:ℕ}{ε:ℝ},24≤N → 0<ε → ε≤1/1000 → ε≤ε₀ → 2*Real.pi*(N:ℝ)*ε≤1/100 →
    ∃C₁ C₂ C₃:ℝ,1≤C₁ ∧ 8≤C₂ ∧ 0<C₃ ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀R>0,∀q:s.carrier,
      let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
      let Y:=fun w:s.carrier=>a • s.position w
      let κ:=surfaceCurvatureScale Y
      let c:=κ q
      let ℓ:=C₁/c
      a*B+5*R≤‖X q‖ → 0<c → 8*C₂*100*ℓ<R →
      (∀w:s.carrier,HasShortPhysicalPath X q w (9*ℓ) → κ w≤2*c) →
      Nonempty (OriginalCapturedSpiralGapWitness s a q ℓ R N ε C₁ C₂ C₃):=by
  classical
  obtain ⟨C_min,ε₀,min8,smallpos,second⟩:=universal_controls_for_transversality_and_all_components_in_the_full_material_gap_between_arbitrary_genuine_disk_turns
  refine ⟨ε₀,smallpos,?_⟩
  intro N ε turns slope small allowed prod
  obtain ⟨C₁,C₂,C₃,c1,cmin,c3,produce⟩:=thin_slab_thm_II_2_2_data_of_propIII11 cm1_prop_III_1_1 N ε C_min (by omega) slope small min8
  have c2:=min8.trans cmin
  refine ⟨C₁,C₂,C₃,c1,c2,c3,?_⟩
  intro s
  obtain ⟨B,bp,disks⟩:=paper_dilated_centered_disks s
  refine ⟨B,bp,?_⟩
  intro a ap R rp q X Y κ c ℓ far kp fits bound
  let Z:=fun p:s.carrier=>Y p-Y q
  let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨t,window,pin,d,_⟩ := disks a ap R rp q far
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
    simp only [X,Y,Z,Function.comp_apply,map_sub,map_smul]
  have fwd{p w:s.carrier}{u:ℝ}(path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) p w u):HasShortPhysicalPath X p w u:=by
    simpa only [one_mul] using path.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [eq,eq,dist_sub_right,one_mul])
  have pos:0<ℓ:=div_pos (zero_lt_one.trans_le c1) kp
  have k:surfaceCurvatureScale Z q=C₁/ℓ:=by rw [cur];dsimp [ℓ];field_simp; rfl
  have room:dist (coordinateToEuclidean (Z q)) 0+R<2*(t/2):=by rw [center,map_zero,dist_self,zero_add];linarith [window.1]
  have control (w:s.carrier) (path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) q w (9*ℓ)) :
      surfaceCurvatureScale Z w ≤ 2*surfaceCurvatureScale Z q := by
    rw [cur,cur]
    exact bound w (fwd path)
  have hpair : ThinSlabPairIII11 disk C₁ 8 q ℓ :=
    ⟨pin',pos,k,fun w close => control w (thin_slab_intrinsic_distance_gives_a_short_original_physical_path disk (by positivity)
      (close.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<9*ℓ)).mpr (by linarith))))⟩
  have gfit : 4*C₂*ℓ<R := by nlinarith only [fits,mul_pos (by linarith:0<C₂) pos]
  obtain ⟨g⟩ := produce s.carrier Z V (t/2) 2 disk q ℓ R hpair rp room gfit
  obtain ⟨band⟩:=second disk hpair rp room turns slope small allowed prod cmin fits g
  exact ⟨⟨t,window,disk,hpair,g,band⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_intrinsically_controlled_high_curvature_core_exhibits_the_actual_large_centered_cut_and_all_cm_data_for_one_genuine_macroscopic_spiral_gap
