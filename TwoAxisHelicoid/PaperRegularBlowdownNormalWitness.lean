import TwoAxisHelicoid.PaperAxesPlaneBlowdownCenterTangency
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

theorem norm_one_field_ultrafilter_limit {ι:Type*} (l:Ultrafilter ι) (n:ι→E3)
    (unit:∀ i,‖n i‖=1) : ∃ b:E3,‖b‖=1 ∧ Tendsto n (l:Filter ι) (𝓝 b) := by
  have h : sphere (0:E3) 1∈l.map n := by
    change ∀ᶠ i in (l:Filter ι),n i∈sphere (0:E3) 1
    exact .of_forall fun i => by simpa [mem_sphere,dist_zero_right] using unit i
  obtain ⟨b,hb,lim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map n) h
  exact ⟨b,by simpa [mem_sphere,dist_zero_right] using hb,lim⟩

/-- Limits of actual unit normals at the parametrized centers of a regular
blowdown patch are unit normals to the derivative of that same patch. -/
theorem actual_patch_center_normal_limit {s:PaperSurface} {a:ℕ→ℝ}
    (positive:∀ j,0<a j) {l:Ultrafilter ℕ} {L:Set E3} {x:E3}
    (P:ActualRegularLimitPatch s a l L x) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {b:E3} (unit:‖b‖=1)
    (conv:Tendsto (fun j => N (coordinateToEuclidean (s.position (P.parameter j 0)))) (l:Filter ℕ) (𝓝 b)) :
    ∀ w:Fin 3→ℝ,w∈(fderiv ℝ P.position 0).range ↔ ⟪coordinateToEuclidean w,b⟫_ℝ=0 := by
  let D:=fderiv ℝ P.position 0
  let z0 : (0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  let T (n:ℕ):=fderiv ℝ (fun w => a n • s.position (P.parameter n w)) 0
  let E:=coordinateToEuclidean.comp D
  let O:=euclideanUnitChartNormal P.position 0
  let e : OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have eqO (w:Fin 3→ℝ) : w∈D.range ↔ ⟪coordinateToEuclidean w,O⟫_ℝ=0 := by
    have c:=chartEuclideanTangent_iff_unitNormal (F:=P.position) (e:=e) (P.regular 0 z0) (coordinateToEuclidean w)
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
      exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (ev.continuousAt.tendsto.comp (P.derivatives.tendsto_at z0))
    have per (j:ℕ) : ⟪U j,N (coordinateToEuclidean (s.position (P.parameter j 0)))⟫_ℝ=0 := by
      let X:=fun z => coordinateToEuclidean (s.position (P.parameter j z))
      have der : HasFDerivAt X ((a j)⁻¹ • coordinateToEuclidean.comp (T j)) 0 := by
        have h:=(coordinateToEuclidean.hasFDerivAt.comp 0 (P.differentiable j 0 z0).hasFDerivAt).const_smul (a j)⁻¹
        change HasFDerivAt (fun z => (a j)⁻¹ • coordinateToEuclidean (a j • s.position (P.parameter j z))) _ 0 at h
        simpa only [map_smul,smul_smul,inv_mul_cancel₀ (positive j).ne',one_smul] using h
      have o:=normal.perpendicular X 0 _ der (.of_forall fun z => ⟨P.parameter j z,rfl⟩) v
      change ⟪(a j)⁻¹ • U j,N (coordinateToEuclidean (s.position (P.parameter j 0)))⟫_ℝ=0 at o
      rw [real_inner_smul_left] at o
      exact (mul_eq_zero.mp o).resolve_left (inv_ne_zero (positive j).ne')
    exact tendsto_nhds_unique (lim.inner conv) (tendsto_const_nhds.congr' (.of_forall fun j => (per j).symm))
  have inj : Injective E:=surfaceCartesianEquiv.symm.injective.comp (P.regular _ z0)
  rcases regular_plane_unit_normal_choices inj (euclideanUnitChartNormal_unit (P.regular _ z0)) unit
    (fun u => (eqO (D u)).mp ⟨u,rfl⟩) orth with a|a
  · intro w;rw [a];exact eqO w
  · intro w;simpa [a] using eqO w

/-- A prescribed regular point can be approximated along the original
common filter by physical points together with unit normals representing
its full tangent plane. -/
theorem actual_blowdown_regular_normal_witness {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) :
    ∃ (p:ℕ→s.carrier) (b:E3), ‖b‖=1 ∧
      Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun j=>N (coordinateToEuclidean (s.position (p j)))) (l:Filter ℕ) (𝓝 b) ∧
      ∀ w:Fin 3→ℝ,w∈A.tangentPlane x ↔ ⟪coordinateToEuclidean w,b⟫_ℝ=0 := by
  let P:=A.patches x hx
  let p:=fun j=>P.parameter j 0
  obtain ⟨b,unit,lim⟩:=norm_one_field_ultrafilter_limit l
    (fun j=>N (coordinateToEuclidean (s.position (p j)))) (fun j=>normal.unit _ ⟨_,rfl⟩)
  have z0:(0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  refine ⟨p,b,unit,?_,lim,?_⟩
  · rw [←P.center]
    convert coordinateToEuclidean.continuous.continuousAt.tendsto.comp (P.values.tendsto_at z0) using 1
    funext j;exact (map_smul coordinateToEuclidean (a j) (s.position (p j))).symm
  · rw [←A.tangentPlane_eq_of_patch hx P z0 P.center]
    exact actual_patch_center_normal_limit A.positive P normal unit lim
end
end TwoAxisHelicoid.Paper
