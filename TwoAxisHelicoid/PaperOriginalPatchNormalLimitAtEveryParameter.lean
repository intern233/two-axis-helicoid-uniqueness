import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
theorem actual_patch_normal_limit_at_every_parameter {s:PaperSurface} {a:ℕ→ℝ}
    (positive:∀ j,0<a j) {l:Ultrafilter ℕ} {L:Set E3} {x:E3}
    (P:ActualRegularLimitPatch s a l L x) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {z:ℂ} (hz:z∈ball 0 (1/4096)) {b:E3} (unit:‖b‖=1)
    (conv:Tendsto (fun j => N (coordinateToEuclidean (s.position (P.parameter j z)))) (l:Filter ℕ) (𝓝 b)) :
    ∀ w:Fin 3→ℝ,w∈(fderiv ℝ P.position z).range ↔ ⟪coordinateToEuclidean w,b⟫_ℝ=0 := by
  let D:=fderiv ℝ P.position z
  let T (n:ℕ):=fderiv ℝ (fun w => a n • s.position (P.parameter n w)) z
  let E:=coordinateToEuclidean.comp D
  let O:=euclideanUnitChartNormal P.position z
  let e : OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have eqO (w:Fin 3→ℝ) : w∈D.range ↔ ⟪coordinateToEuclidean w,O⟫_ℝ=0 := by
    have c:=chartEuclideanTangent_iff_unitNormal (F:=P.position) (e:=e) (P.regular z hz) (coordinateToEuclidean w)
    constructor
    · rintro ⟨u,hu⟩
      exact c.mp ⟨u,congrArg coordinateToEuclidean hu⟩
    · intro orth
      obtain ⟨u,hu⟩:=c.mpr orth
      exact ⟨u,surfaceCartesianEquiv.symm.injective hu⟩
  have orth (v:ℂ) : ⟪E v,b⟫_ℝ=0 := by
    let U (n:ℕ):=coordinateToEuclidean (T n v)
    have lim : Tendsto U (l:Filter ℕ) (𝓝 (E v)) := by
      have ev : Continuous (fun t:ℂ →L[ℝ] (Fin 3→ℝ) => t v):=continuous_id.clm_apply continuous_const
      exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (ev.continuousAt.tendsto.comp (P.derivatives.tendsto_at hz))
    have per (j:ℕ) : ⟪U j,N (coordinateToEuclidean (s.position (P.parameter j z)))⟫_ℝ=0 := by
      let X:=fun z => coordinateToEuclidean (s.position (P.parameter j z))
      have der : HasFDerivAt X ((a j)⁻¹ • coordinateToEuclidean.comp (T j)) z := by
        have h:=(coordinateToEuclidean.hasFDerivAt.comp z (P.differentiable j z hz).hasFDerivAt).const_smul (a j)⁻¹
        change HasFDerivAt (fun z => (a j)⁻¹ • coordinateToEuclidean (a j • s.position (P.parameter j z))) _ z at h
        simpa only [map_smul,smul_smul,inv_mul_cancel₀ (positive j).ne',one_smul] using h
      have o:=normal.perpendicular X z _ der (.of_forall fun z => ⟨P.parameter j z,rfl⟩) v
      change ⟪(a j)⁻¹ • U j,N (coordinateToEuclidean (s.position (P.parameter j z)))⟫_ℝ=0 at o
      rw [real_inner_smul_left] at o
      exact (mul_eq_zero.mp o).resolve_left (inv_ne_zero (positive j).ne')
    exact tendsto_nhds_unique (lim.inner conv) (tendsto_const_nhds.congr' (.of_forall fun j => (per j).symm))
  have inj : Injective E:=surfaceCartesianEquiv.symm.injective.comp (P.regular _ hz)
  rcases regular_plane_unit_normal_choices inj (euclideanUnitChartNormal_unit (P.regular _ hz)) unit
    (fun u => (eqO (D u)).mp ⟨u,rfl⟩) orth with a|a
  · intro w;rw [a];exact eqO w
  · intro w;simpa [a] using eqO w

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_patch_normal_limit_at_every_parameter
