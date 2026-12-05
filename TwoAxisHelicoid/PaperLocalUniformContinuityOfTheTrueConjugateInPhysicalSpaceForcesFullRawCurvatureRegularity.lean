import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityCarriesVanishingPhysicalSheetGapsWithUniformlyDistinctGenuineConjugates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- Uniform continuity of the *actual* scaled conjugate as a function of
physical space on one ball rules out curvature blowup there. This gives
an eventual bound for the original sequence, without assuming that a
regular/singular decomposition has already been selected. -/
theorem an_eventually_spatially_equicontinuous_genuine_conjugate_forces_one_uniform_curvature_bound_near_every_nonzero_center
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}(kc:IsCompact K)(normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Q ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    {z:E3}(nz:z≠0){ρ:ℝ}(rp:0<ρ) :
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    (∀ε>0,∃δ>0,∀ᶠ i in atTop,∀u v:s.carrier,X i u∈ball z ρ → X i v∈ball z ρ →
      dist (X i u) (X i v)<δ → dist (Y i u) (Y i v)<ε) →
    ∃r>0,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z r → κ i p≤B := by
  intro X Y κ continuous
  by_contra no
  let δ:=fun k:ℕ=>1/((k:ℝ)+1)
  have dp(k:ℕ):0<δ k:=by dsimp [δ];positivity
  have pick(k:ℕ):∃i:ℕ,k ≤ i ∧ ∃p:s.carrier,X i p∈ball z (δ k) ∧ (k:ℝ)<κ i p:=by
    by_contra! bound
    exact no ⟨δ k,dp k,(k:ℝ),eventually_atTop.mpr ⟨k,fun _ hi p h=>bound _ hi p h⟩⟩
  choose j hj p hp hk using pick
  have tj:Tendsto j atTop atTop:=tendsto_atTop.mpr (fun k=>(eventually_ge_atTop k).mono (fun n hn=>hn.trans (hj n)))
  have td:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have cv:Tendsto (fun k=>X (j k) (p k)) atTop (𝓝 z):=Metric.tendsto_nhds.mpr (by
    intro t ht
    filter_upwards [(tendsto_order.mp td).2 t ht] with k kt
    exact (mem_ball.mp (hp k)).trans kt)
  have blow(V:Set E3)(nb:V∈𝓝 z)(C:ℝ):∀ᶠ n in atTop,∃q:s.carrier,X (j n) q∈V ∧ C<κ (j n) q:=by
    filter_upwards [cv nb,(tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ))) C] with k hit big
    exact ⟨p k,hit,big.trans_lt (hk k)⟩
  obtain ⟨τ,tp,coalesce⟩:=every_nonzero_original_blowdown_singularity_has_nearby_spatially_coalescing_material_sheets_with_a_uniformly_positive_gap_in_the_true_conjugates_of_any_compatible_true_end_companion
    s kc normal law (a:=a ∘ j) (fun k=>ap (j k)) (shr.comp tj) z nz blow ρ rp
  obtain ⟨d,ds,mod⟩:=continuous τ tp
  obtain ⟨i,hard,easy⟩:=((coalesce d ds).and (tj mod)).exists
  obtain ⟨u,v,in1,in2,uv,gap⟩:=hard
  exact gap.not_gt (easy u v in1 in2 uv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_eventually_spatially_equicontinuous_genuine_conjugate_forces_one_uniform_curvature_bound_near_every_nonzero_center

