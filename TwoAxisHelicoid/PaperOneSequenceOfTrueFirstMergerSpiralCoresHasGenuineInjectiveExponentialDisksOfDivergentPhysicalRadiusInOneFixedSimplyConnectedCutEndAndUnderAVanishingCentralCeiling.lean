import TwoAxisHelicoid.PaperEveryFirstMergerHasMacroscopicSpiralCoresOfArbitrarilyLargeAbsoluteCompanionHeightWhoseEntireIntrinsicBallStaysInTheEndAndBelowTheCentralCeiling
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperOneTrueCompanionOfEveryOriginalSurfaceHasClosedNoncompactLevelsCuttingItsEndIntoSimplyConnectedRegionsInEveryDirectionOfUnboundedCompanionHeight
import TwoAxisHelicoid.PaperAnyPrescribedTrueEndCompanionHasUnboundedAbsoluteHeightOnMacroscopicSpiralCoresOfFirstMergersWithOneSidedIntrinsicBallsEscapingEveryOriginalCompactum
import TwoAxisHelicoid.PaperOnShrinkingPhysicalScalesAnExteriorThresholdFixedInTheOriginalSurfaceSufficesForTheGlobalEndCompanionPathBudget
import TwoAxisHelicoid.PaperAWholeOriginalPhysicalIntrinsicBallWhoseShortPathsStayInsideAnOpenRegionWithSimplyConnectedComponentsHasInjectiveExponentialCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- On the original first-merger filter there are expanding normal intrinsic disks in one fixed cut end. Every disk is embedded by its actual physical exponential map and stays below a vanishing height. -/
theorem one_sequence_of_actual_first_merger_spiral_cores_has_expanding_normal_riemannian_disks_in_a_fixed_cut_end_below_a_vanishing_ceiling
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃(K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ),IsCompact K ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>|inner ℝ (a i • coordinateToEuclidean (Y (p i))) n|) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<S i ∧ 0<κ i (p i) ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          ∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨
              riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i))→
            q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹ := by
  classical
  intro X κ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let Z:=coordinateToEuclidean ∘ s.position
  obtain ⟨K,Y,R,kc,rc,ru,ro,law,cuts⟩:=one_genuine_original_companion_has_a_closed_noncompact_constant_level_cutting_the_end_into_simply_connected_regions_in_every_unbounded_direction s
  obtain ⟨n,sign,cn,w,ws,wl,wu,all⟩:=every_prescribed_true_end_companion_has_arbitrarily_large_absolute_height_on_one_sided_spiral_core_balls_of_a_genuine_first_merger D flat normal K Y R kc rc ru ro law
  have choice:∃(A J:Set s.carrier)(r₀ T:ℝ),IsCompact J ∧ IsClosed A ∧
      (∀q∈A,r₀≤‖Z q‖→|inner ℝ (coordinateToEuclidean (Y q)) n|≤T) ∧
      ∀p∈Jᶜ\A,IsSimplyConnected (connectedComponentIn (Jᶜ\A) p):=by
    rcases cuts n cn.1 with ⟨r₀,T,cap⟩|⟨A,J,c,jc,ac,_,_,level,simply⟩
    · exact ⟨univ,∅,r₀,T,isCompact_empty,isClosed_univ,fun q _=>cap q,fun p hp=>False.elim (hp.2 (mem_univ p))⟩
    · exact ⟨A,J,0,|c|,jc,ac,fun q hq _=>by rw [level q hq],simply⟩
  obtain ⟨A,J,r₀,T,jc,ac,cap,simply⟩:=choice
  let U:=Jᶜ\A
  have op:IsOpen U:=jc.isClosed.isOpen_compl.sdiff ac
  obtain ⟨j₀,jbound⟩:=(jc.image (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).isBounded.subset_closedBall (0:E3)
  obtain ⟨d₀,_,cost⟩:=a_fixed_unscaled_exterior_threshold_is_enough_for_the_uniform_scaled_end_companion_path_bound_with_vanishing_error s D.marks.positive D.marks.shrinks kc law
  have van:Tendsto (fun i=>a i*T) atTop (𝓝 0):=by simpa only [zero_mul] using D.marks.shrinks.mul_const T
  refine ⟨n,sign,cn,w,ws,wl,wu,K,Y,R,kc,law,U,op,simply,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,pos,small,lp,cb,chooseCore⟩:=all count slope sp
  let d:=fun j:ℕ=>(j:ℝ)+1
  have dp(j:ℕ):0<d j:=by dsimp only [d];positivity
  let test:=fun (j i:ℕ) (p:s.carrier)=>X i p∈ball w (d j)⁻¹ ∧ d j<κ i p ∧ 0<κ i p ∧
    Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) p (C/κ i p) L M σ) ∧
    d j < |inner ℝ (a i • coordinateToEuclidean (Y p)) n| ∧
    IsNormalIntrinsicBall s.physicalInducedMetric p (d j/a i) ∧
    ∀q:s.carrier,HasShortPhysicalPath (X i) p q (d j)→q∈U ∧ d j < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(d j)⁻¹
  have each(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃p,test j i p:=by
    let P:=max (max r₀ j₀) (max d₀ (d j))
    have gh:=chooseCore (d j) (dp j) (d j)⁻¹ (inv_pos.mpr (dp j)) (d j)⁻¹ (inv_pos.mpr (dp j)) (d j) P (2*d j+4)
    filter_upwards [gh,(cost 1 zero_lt_one).filter_mono D.finer,(van.eventually_lt_const (show (0:ℝ)<1 by norm_num)).filter_mono D.finer] with i ⟨p,near,large,posc,spiral,huge,lawBall⟩ bound err
    have self:HasShortPhysicalPath (X i) p p (d j):=by
      exact ⟨Path.refl p,0,by simpa using (dp j).le,by intro x y;simp only [Function.comp_apply,Path.refl_apply,edist_self,ENNReal.coe_zero,zero_mul,le_refl]⟩
    have lowD:d₀≤P:=(le_max_left _ _).trans (le_max_right _ _)
    have lowR:r₀≤P:=(le_max_left _ _).trans (le_max_left _ _)
    have lowJ:j₀≤P:=(le_max_right _ _).trans (le_max_left _ _)
    have lowB:d j≤P:=(le_max_right _ _).trans (le_max_right _ _)
    have safety(q:s.carrier)(path:HasShortPhysicalPath (X i) p q (d j)):q∈U:=by
      have orig:=lawBall q path
      refine ⟨fun inJ=>(lowJ.trans_lt orig.1).not_ge (mem_closedBall_zero_iff.mp (jbound (mem_image_of_mem _ inJ))),?_⟩
      intro onA
      have close:=bound n cn.1 p q (lowD.trans (lawBall p self).1.le) (lowD.trans orig.1.le) (d j) path
      have upper:=cap q onA (lowR.trans orig.1.le)
      let h:=fun z:s.carrier=>inner ℝ (a i • coordinateToEuclidean (Y z)) n
      have boundQ:|h q|<1:=by
        dsimp only [h]
        rw [real_inner_smul_left,abs_mul,abs_of_pos (D.marks.positive i)]
        exact (mul_le_mul_of_nonneg_left upper (D.marks.positive i).le).trans_lt err
      rw [inner_sub_left] at close
      change |h q-h p|≤d j+1 at close
      have tri:=abs_sub_le (h p) (h q) 0
      rw [sub_zero,sub_zero,abs_sub_comm (h p)] at tri
      change 2*d j+4 < |h p| at huge
      linarith only [huge,tri,close,boundQ,dp j]
    refine ⟨p,near,large,posc,spiral,(show d j≤2*d j+4 by linarith only [dp j]).trans_lt huge,an_original_intrinsic_ball_whose_short_paths_remain_in_an_open_region_with_simply_connected_components_is_a_normal_intrinsic_ball s (D.marks.positive i) (dp j) p op simply safety,?_⟩
    exact fun q path=>⟨safety q path,lowB.trans_lt (lawBall q path).1,(lawBall q path).2⟩
  obtain ⟨k,high,diag⟩:=diverging_diagonal_of_eventually_each D.finer (fun j i=>∃p,test j i p) each
  let p:=fun i=>if h:∃v,test (k i) i v then h.choose else core
  let S:=fun i=>d (k i)
  have ok:∀ᶠ i in (D.l:Filter ℕ),test (k i) i (p i):=diag.mono (fun i h=>by simpa [p,h] using h.choose_spec)
  have big:Tendsto S (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ (show Tendsto (fun i=>(k i:ℝ)) (D.l:Filter ℕ) atTop from tendsto_natCast_atTop_atTop.comp high)
    exact Filter.Eventually.of_forall (fun _=>le_add_of_nonneg_right zero_le_one)
  have smallRad:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp big
  refine ⟨σ,L,C,pos,small,lp,cb,p,S,big,Metric.tendsto_nhds.mpr ?_,tendsto_atTop_mono' _ (ok.mono fun _ h=>h.2.1.le) big,tendsto_atTop_mono' _ (ok.mono fun _ h=>h.2.2.2.2.1.le) big,?_⟩
  · intro ε ep
    filter_upwards [smallRad.eventually_lt_const ep,ok] with i lo h
    exact (mem_ball.mp h.1).trans lo
  · filter_upwards [ok] with i h
    refine ⟨dp _,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,?_⟩
    intro q near
    apply h.2.2.2.2.2.2 q
    rcases near with path|close
    · exact path
    · have start:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric (coordinateToEuclidean ∘ s.position) s.physical_position_smooth_immersion.1 (fun _ _=>rfl) (p i) q (div_pos (dp _) (D.marks.positive i)) close
      have scale(u v:s.carrier):dist (X i u) (X i v)=a i*dist (coordinateToEuclidean (s.position u)) (coordinateToEuclidean (s.position v)):=by
        change dist (a i • _) (a i • _)=_
        rw [dist_smul₀,Real.norm_of_nonneg (D.marks.positive i).le]
      convert start.of_dist_scale (D.marks.positive i) scale using 1
      field_simp [S,(D.marks.positive i).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sequence_of_actual_first_merger_spiral_cores_has_expanding_normal_riemannian_disks_in_a_fixed_cut_end_below_a_vanishing_ceiling
