import TwoAxisHelicoid.PaperEveryFirstMergerHasMacroscopicSpiralCoresOfArbitrarilyLargeAbsoluteCompanionHeightWhoseEntireIntrinsicBallStaysInTheEndAndBelowTheCentralCeiling
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- No further subsequence is needed: the chosen cores of the same actual
atlas have expanding physical intrinsic balls entirely below a vanishing
height, with every point of these balls escaping every fixed original compact set. -/
theorem one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls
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
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>|inner ℝ (a i • coordinateToEuclidean (Y (p i))) n|) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<S i ∧ 0<κ i (p i) ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          ∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨
              riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i))→
            S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹ := by
  classical
  intro X κ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨n,sign,cn,w,ws,wl,wu,K,Y,R,kc,law,all⟩:=each_first_merger_has_genuine_macroscopic_spiral_cores_of_unbounded_absolute_companion_height_with_one_sided_intrinsic_balls_avoiding_arbitrary_fixed_original_balls D flat normal
  refine ⟨n,sign,cn,w,ws,wl,wu,K,Y,R,kc,law,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,pos,small,lp,cb,chooseCore⟩:=all count slope sp
  let d:=fun j:ℕ=>(j:ℝ)+1
  have dp(j:ℕ):0<d j:=by dsimp only [d];positivity
  let test:=fun (j i:ℕ) (p:s.carrier)=>X i p∈ball w (d j)⁻¹ ∧ d j<κ i p ∧ 0<κ i p ∧
    Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) p (C/κ i p) L M σ) ∧
    d j < |inner ℝ (a i • coordinateToEuclidean (Y p)) n| ∧
    ∀q:s.carrier,HasShortPhysicalPath (X i) p q (d j)→d j < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(d j)⁻¹
  have each(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃p,test j i p:=chooseCore (d j) (dp j) (d j)⁻¹ (inv_pos.mpr (dp j)) (d j)⁻¹ (inv_pos.mpr (dp j)) (d j) (d j) (d j)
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
    refine ⟨dp _,h.2.2.1,h.2.2.2.1,?_⟩
    intro q near
    apply h.2.2.2.2.2 q
    rcases near with path|close
    · exact path
    · have start:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric (coordinateToEuclidean ∘ s.position) s.physical_position_smooth_immersion.1 (fun _ _=>rfl) (p i) q (div_pos (dp _) (D.marks.positive i)) close
      have scale(u v:s.carrier):dist (X i u) (X i v)=a i*dist (coordinateToEuclidean (s.position u)) (coordinateToEuclidean (s.position v)):=by
        change dist (a i • _) (a i • _)=_
        rw [dist_smul₀,Real.norm_of_nonneg (D.marks.positive i).le]
      convert start.of_dist_scale (D.marks.positive i) scale using 1
      field_simp [S,(D.marks.positive i).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls
