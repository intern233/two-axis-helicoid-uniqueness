import TwoAxisHelicoid.PaperEachChosenFamilyOfCriticalFirstMergerBridgesHasTrueMaterialMarksConvergingToOneFixedCentralUnitSingularityAlongTheSameOriginalUltrafilter
import TwoAxisHelicoid.PaperEachSampleNearANonzeroSingularityReachesACoreWithTwoOppositeMacroscopicSpiralsAndAUniformBoundOnAllItsInterleavingComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One fixed prescribed bridge family on the exact first-merger scale carries
marks tending to a single central unit singularity. On the same filter these
marks have vanishingly short original paths to diverging curvature cores whose
two genuine oppositely oriented sheets have a common positive outer radius. -/
theorem every_prescribed_critical_first_merger_bridge_family_approaches_one_central_unit_singularity_by_marks_on_the_bridge_and_vanishing_short_paths_to_macroscopic_opposite_spiral_cores
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0)(E:ℕ→Set s.carrier):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    (∀ᶠ i in (D.l:Filter ℕ),IsPreconnected (E i) ∧ core∈E i ∧ D.marks.point i∈E i ∧
      ∀q∈E i,‖Y i q‖≤1)→∃v∈D.P,inner ℝ v m=0 ∧ ‖v‖=1 ∧ ∃p:ℕ→s.carrier,
      (∀ᶠ i in (D.l:Filter ℕ),p i∈E i) ∧ Tendsto (fun i=>Y i (p i)) (D.l:Filter ℕ) (𝓝 v) ∧
      ∀{n:ℕ},24≤n→∀{η:ℝ},0<η→∃σ L C M:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<M ∧
        ∀ν:E3→E3,IsGeometricUnitNormalField s.image ν→∃q:ℕ→s.carrier,∃δ:ℕ→ℝ,
          Tendsto δ (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>Y i (q i)) (D.l:Filter ℕ) (𝓝 v) ∧
          Tendsto (fun i=>κ i (q i)) (D.l:Filter ℕ) atTop ∧
          ∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (Y i) (p i) (q i) (δ i) ∧ 0<κ i (q i) ∧
            Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (q i) (C/κ i (q i)) L n σ) ∧
            OriginalSpiralGapComponentBound s (a i) (q i) (C/κ i (q i)) n σ M := by
  classical
  intro Y κ bridges
  obtain ⟨v,vs,vl,vu,p,pm,lim⟩:=each_prescribed_family_of_original_critical_first_merger_bridges_has_its_own_true_material_samples_converging_to_one_fixed_central_unit_singularity_on_the_same_filter D flat E bridges
  refine ⟨v,vs,vl,vu,p,pm,lim,?_⟩
  intro n turns η ep
  have nz:v≠0:=norm_ne_zero_iff.mp (by rw [vu];norm_num)
  obtain ⟨σ,L,C,M,sp,sm,lp,cap,mp,gen⟩:=every_actual_sample_near_a_nonzero_singularity_reaches_a_macroscopic_original_spiral_core_with_a_uniform_number_of_all_interleaving_components s D.marks.positive D.marks.shrinks v nz (D.singular v vs) turns ep
  refine ⟨σ,L,C,M,sp,sm,lp,cap,mp,?_⟩
  intro ν nor
  let d:=fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)
  have dz:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let P:=fun k i:ℕ=>∃q:s.carrier,HasShortPhysicalPath (Y i) (p i) q (d k) ∧ (k:ℝ)<κ i q ∧ 0<κ i q ∧
    Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) q (C/κ i q) L n σ) ∧
    OriginalSpiralGapComponentBound s (a i) q (C/κ i q) n σ M
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),P k i:=by
    have positive:0<d k:=by dsimp only [d];positivity
    obtain ⟨h,hp,rows⟩:=gen ν nor (d k) positive (k:ℝ)
    filter_upwards [rows.filter_mono D.finer,lim (ball_mem_nhds _ hp)] with i row hit
    exact row (p i) hit
  obtain ⟨k,kg,ok⟩:=diverging_diagonal_of_eventually_each D.finer P each
  let q:=fun i=>if h:P (k i) i then h.choose else p i
  have marks:∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (Y i) (p i) (q i) (d (k i)) ∧ (k i:ℝ)<κ i (q i) ∧ 0<κ i (q i) ∧
    Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (q i) (C/κ i (q i)) L n σ) ∧
    OriginalSpiralGapComponentBound s (a i) (q i) (C/κ i (q i)) n σ M:=by
    filter_upwards [ok] with i good
    simpa only [q,dite_eq_left good] using good.choose_spec
  refine ⟨q,d ∘ k,dz.comp kg,?_,?_,marks.mono fun _ h=>⟨h.1,h.2.2⟩⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [marks,Metric.tendsto_nhds.mp lim (ε/2) (half_pos ep),(dz.comp kg).eventually_lt_const (half_pos ep)] with i good near small
    change d (k i)<ε/2 at small
    have dist:=good.1.dist_le
    exact (dist_triangle _ (Y i (p i)) _).trans_lt (by linarith only [dist,near,small])
  · apply Filter.tendsto_atTop.mpr
    intro R
    obtain ⟨j,hj⟩:=exists_nat_gt R
    filter_upwards [kg.eventually_ge_atTop j,marks] with i large valid
    exact hj.le.trans ((Nat.cast_le.mpr large).trans valid.2.1.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_critical_first_merger_bridge_family_approaches_one_central_unit_singularity_by_marks_on_the_bridge_and_vanishing_short_paths_to_macroscopic_opposite_spiral_cores
