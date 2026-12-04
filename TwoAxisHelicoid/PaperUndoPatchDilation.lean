import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- Undo a constant change of ambient scale on an actual regular limit
patch. Its physical positions, derivatives and original sequence indices
are recovered on the same ultrafilter. -/
theorem actual_limit_patch_undo_positive_dilation
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {c:ℝ} (cp:0<c) {L L':Set E3} {x:E3}
    (Q:ActualRegularLimitPatch s (fun n=>c*a n) l L' (c • x))
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃Y:ActualRegularLimitPatch s a l L x,Y.position=(fun z=>c⁻¹ • Q.position z) := by
  let T: (Fin 3→ℝ)→L[ℝ](Fin 3→ℝ):=c⁻¹ • ContinuousLinearMap.id ℝ _
  let D: (ℂ→L[ℝ](Fin 3→ℝ))→L[ℝ](ℂ→L[ℝ](Fin 3→ℝ)):=c⁻¹ • ContinuousLinearMap.id ℝ _
  let b(n:ℕ)(z:ℂ):=a n • s.position (Q.parameter n z)
  let b'(n:ℕ)(z:ℂ):=(c*a n) • s.position (Q.parameter n z)
  let Z(z:ℂ):=c⁻¹ • Q.position z
  have eq(n:ℕ):b n=T ∘ b' n:=by funext z; simp [b,b',T,smul_smul,cp.ne']
  have dt(n:ℕ)(z:ℂ)(hz:z∈ball 0 (1/4096)):HasFDerivAt (b n) (D (fderiv ℝ (b' n) z)) z:=by
    rw [eq]
    exact ((Q.differentiable n z hz).hasFDerivAt.const_smul c⁻¹)
  have dZ(z:ℂ)(hz:z∈ball 0 (1/4096)):HasFDerivAt Z (D (fderiv ℝ Q.position z)) z :=
    (Q.analytic z hz).differentiableAt.hasFDerivAt.const_smul c⁻¹
  have vals:TendstoLocallyUniformlyOn b Z (l:Filter ℕ) (ball 0 (1/4096)) :=
    (T.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).congr
      (fun n z _ => (congrFun (eq n) z).symm)
  have deriv:TendstoLocallyUniformlyOn (fun n=>fderiv ℝ (b n)) (fderiv ℝ Z) (l:Filter ℕ) (ball 0 (1/4096)):=
    ((D.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.derivatives).congr
      (fun n z hz=>(dt n z hz).fderiv.symm)).congr_right (fun z hz=>(dZ z hz).fderiv.symm)
  refine ⟨⟨Q.parameter,Z,?_,fun z hz=>(Q.analytic z hz).const_smul (c:=c⁻¹),
    fun z hz=>(Q.harmonic z hz).const_smul (c:=c⁻¹),?_,?_,?_,
    fun n z hz=>(dt n z hz).differentiableAt,vals,deriv⟩,rfl⟩
  · simp only [Z,map_smul,Q.center,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]
  · intro z hz
    rw [conformalCoordinateDerivatives_iff_dot (dZ z hz).differentiableAt,(dZ z hz).fderiv]
    obtain ⟨e,o⟩:=(conformalCoordinateDerivatives_iff_dot (Q.analytic z hz).differentiableAt).mp (Q.conformal z hz)
    simp only [D,_root_.smul_apply,ContinuousLinearMap.id_apply,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    exact ⟨by rw [e],by rw [o,mul_zero,mul_zero]⟩
  · intro z hz
    rw [(dZ z hz).fderiv]
    intro v w eq
    exact Q.regular z hz ((smul_right_injective _ (inv_ne_zero cp.ne')) eq)
  · intro z hz
    apply limit_of_actual_points_mem_spatial_limit
      (X:=fun n q=>a n • coordinateToEuclidean (s.position q)) (p:=fun n=>Q.parameter n z) _
      (show Tendsto (fun n=>a n • coordinateToEuclidean (s.position (Q.parameter n z)))
        (l:Filter ℕ) (𝓝 (coordinateToEuclidean (Z z))) from ?_)
    · intro y hy
      obtain ⟨V,nV,miss⟩:=outside y hy
      exact ⟨V,nV,finer miss⟩
    · convert (coordinateToEuclidean.continuous.tendsto (Z z)).comp (vals.tendsto_at hz) using 1
      funext n
      exact (map_smul coordinateToEuclidean (a n) (s.position (Q.parameter n z))).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_limit_patch_undo_positive_dilation
