import TwoAxisHelicoid.PaperHighCurvatureDirectionsAtInfinityOfAnAlignedPointedSpiralCoreHaveUniformNonzeroAxialComponentAndAntipodalEndsGiveBothSignsOfUnboundedHeightTimesCurvature
import TwoAxisHelicoid.PaperOneSequenceOfActualMacroscopicFirstMergerSpiralCoresHasDivergentCurvatureAndAbsoluteCompanionHeightAndExpandingOneSidedRiemannianBallsEscapingAllOriginalCompactSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The single sequence with growing one-sided material balls realizes the full pointed
cone restriction. Any antipodal radially large-curvature directions on this exact zoom
therefore give genuinely sampled curvature with unbounded positive and negative translated
height times curvature, in its actual macroscopic normal direction. -/
theorem every_first_merger_has_one_sequence_of_actual_spiral_cores_with_growing_one_sided_balls_and_a_pointed_cone_constraining_all_its_high_curvature_directions
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃γ>0,∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C J:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧ 0<J ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          ∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (S i)→S i<‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
        let Q:=fun (x:E3)(t:ℝ)=>∃v:ℕ→s.carrier,
          Tendsto (fun i=>κ i (p i) • (X i (v i)-X i (p i))) (D.l:Filter ℕ) (𝓝 x) ∧
          ∀ᶠ i in (D.l:Filter ℕ),t≤κ i (v i)/κ i (p i)
        (∀x:E3,J<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀t:ℝ,Q x t→γ*‖x‖*t≤1) ∧
        ∀e:E3,(∀v:E3,v=e ∨ v= -e → ∃(x:ℕ→E3)(k:ℕ→ℝ),Tendsto (fun j=>‖x j‖) atTop atTop ∧
          Tendsto (fun j=>‖x j‖⁻¹ • x j) atTop (𝓝 v) ∧ Tendsto (fun j=>‖x j‖*k j) atTop atTop ∧ ∀j,Q (x j) (k j)) →
          γ≤|inner ℝ e n| ∧ ∀u:E3,u=n ∨ u= -n → ∃(x:ℕ→E3)(k:ℕ→ℝ),(∀j,Q (x j) (k j)) ∧
            ∀H:ℝ,Tendsto (fun j=>(inner ℝ (x j) u-H)*k j) atTop atTop:=by
  intro X κ
  obtain ⟨γ,gp,angles⟩:=actual_macroscopic_graph_cores_on_any_nonzero_flat_level_have_a_pointed_equatorial_cone_excluding_all_large_radius_times_curvature_seeds
  obtain ⟨n,sign,plane,w,ws,wh,wu,_,_,_,_,_,all⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  refine ⟨γ,gp,n,sign,plane,w,ws,wh,wu,?_⟩
  intro M count slope sp
  obtain ⟨τ,tp,cone⟩:=angles M (by omega)
  obtain ⟨σ,L,C,σp,σs,lp,c1,p,S,sg,pw,cv,_,material⟩:=all count (min slope τ) (lt_min sp tp)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨J,jp,ctrl⟩:=cone s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz wh plane lp σp (σs.trans (min_le_right _ _)) (zero_lt_one.trans_le c1)
  refine ⟨σ,L,C,J,σp,σs.trans (min_le_left _ _),lp,c1,jp,p,S,sg,pw,cv,material.mono (fun i h=>⟨h.2.2.1,fun q path=>h.2.2.2 q (Or.inl path)⟩),?_⟩
  intro Q
  let c:=fun i=>max 1 (κ i (p i))
  have pos(i:ℕ):0<c i:=zero_lt_one.trans_le (le_max_left _ _)
  have eq:∀ᶠ i in (D.l:Filter ℕ),c i=κ i (p i):=(cv.eventually_ge_atTop 1).mono fun i h=>max_eq_right h
  have sheets:∀ᶠ i in (D.l:Filter ℕ),∃b:ℝ,Nonempty (OriginalAnchoredBlowupGraph (X i) (fun q=>a i • s.position q) (p i) (C/c i) L M σ b):=by
    filter_upwards [eq,material] with i same h
    obtain ⟨G⟩:=h.2.2.1
    exact ⟨0,same.symm ▸ (show Nonempty (OriginalAnchoredBlowupGraph (X i) (fun q=>a i • s.position q) (p i) (C/κ i (p i)) L M σ 0) from ⟨G.first⟩)⟩
  have con(x:E3)(large:J<‖x‖)(angle:|inner ℝ x n|<γ*‖x‖)(t:ℝ)(seed:Q x t):γ*‖x‖*t≤1:=by
    obtain ⟨v,hit,cur⟩:=seed
    apply ctrl p c pos (cv.congr' (eq.mono (fun _ h=>h.symm))) pw sheets x large angle v
    · exact hit.congr' (eq.mono fun i h=>congrArg (fun t:ℝ=>t • (X i (v i)-X i (p i))) h.symm)
    · filter_upwards [eq,cur] with i h v
      simpa only [h] using v
  exact ⟨con,fun _ rays=>two_antipodal_pointed_high_curvature_directions_force_both_signs_of_unbounded_translated_height_times_curvature Q n gp con rays⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_sequence_of_actual_spiral_cores_with_growing_one_sided_balls_and_a_pointed_cone_constraining_all_its_high_curvature_directions

