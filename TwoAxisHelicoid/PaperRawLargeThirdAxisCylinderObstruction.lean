import TwoAxisHelicoid.PaperRawNoFarClosedSectionOverAxesPlane
import TwoAxisHelicoid.PaperCompactOpenHeightBandSection
import TwoAxisHelicoid.PaperAxesPlaneProjectionOpenChart
import TwoAxisHelicoid.PaperAngularGraphBaseChange
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology Manifold
noncomputable section

/-- A large physical cylinder about the third axis cannot have an
isolated band of regular, transversely projected points containing
the original first axis. There must be a point at its upper/lower
boundary or a tangent plane containing the third direction. -/
theorem raw_large_cylinder_about_third_axis_has_boundary_or_vertical_tangent (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position) :
    ∃ R:ℝ,0≤R ∧ ∀ r:ℝ,R<r → ∀ H:ℝ,0<H → ∀ {N:E3→E3},
      IsGeometricUnitNormalField s.image N →
      ∃ q:s.image,‖spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))‖=r ∧
        (|(q:E3) 1|=H ∨ (|(q:E3) 1|<H ∧ N q 1=0)) := by
  obtain ⟨R,Rp,forbid⟩:=raw_no_far_closed_section_over_plane_of_axes s horizontal vertical
  refine ⟨R,Rp,?_⟩
  intro r far H Hp N normal
  have rp:=Rp.trans_lt far
  by_contra no
  let A:=sphere (0:ℂ) 1
  let _ : PreconnectedSpace A := Subtype.preconnectedSpace (isPreconnected_sphere (by norm_num [Complex.rank_real_complex]) (0:ℂ) 1)
  let P:=fun q:s.image => spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))
  let h:=fun q:s.image => (q:E3) 1
  let b:C(A,ℂ):=⟨fun z => r • (z:ℂ),(continuous_const (y:=r)).smul (show Continuous (fun z:A => (z:ℂ)) from continuous_subtype_val)⟩
  let Q:=fun z:A × ℝ => (![ (b z.1).re,z.2,(b z.1).im]:Fin 3→ℝ)
  have cq : Continuous Q := by apply continuous_pi;intro i;fin_cases i <;> dsimp [Q] <;> fun_prop
  let B:= {z:A × ℝ | coordinateToEuclidean (Q z)∈s.image}
  have closedImage : IsClosed s.image :=
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have closed : IsClosed B:=closedImage.preimage (coordinateToEuclidean.continuous.comp cq)
  let p:=fun z:B => (⟨coordinateToEuclidean (Q z.val),z.property⟩:s.image)
  have cp : Continuous p:=((coordinateToEuclidean.continuous.comp cq).comp continuous_subtype_val).subtype_mk _
  have proj (z:B) : P (p z)=b z.val.1 := Complex.ext rfl rfl
  have rad (z:B) : ‖P (p z)‖=r := by
    rw [proj]
    change ‖r • (z.val.1:ℂ)‖=r
    rw [norm_smul,Real.norm_of_nonneg rp.le,mem_sphere_zero_iff_norm.mp z.val.1.property,mul_one]
  have forbidden (z:B) : ¬(|z.val.2|=H ∨ (|z.val.2|<H ∧ N (p z) 1=0)) :=
    fun bad => no ⟨p z,rad z,bad⟩
  let C : (Fin 3→ℝ) ≃ₜ ℂ × ℝ := {
    toFun := fun y => (spatialGraphProjection 0 2 y,y 1)
    invFun := fun y => ![y.1.re,y.2,y.1.im]
    left_inv := by intro y;funext i;fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨x,y⟩,z⟩;rfl
    continuous_toFun := (spatialGraphProjection 0 2).continuous.prodMk (continuous_apply 1)
    continuous_invFun := by apply continuous_pi;intro i;fin_cases i <;> dsimp <;> fun_prop }
  have embed : IsEmbedding (fun x:s.image => (P x,h x)) :=
    C.isEmbedding.comp (surfaceCartesianEquiv.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  have hM:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨S,hs⟩:=geometric_unit_normal_has_induced_atlas hM normal
  have chart:=height_family_local_chart_over_base_change P h embed b
    {q:s.image | N q 1≠0} (raw_axes_plane_projection_open_local_chart hM normal hs)
    B (by
      intro z
      constructor
      · intro hz;exact ⟨p ⟨z,hz⟩,proj _,rfl⟩
      · rintro ⟨x,eq1,eq2⟩
        have eq : WithLp.ofLp (x:E3)=Q z := by
          funext i;fin_cases i
          · exact congrArg Complex.re eq1
          · exact eq2
          · exact congrArg Complex.im eq1
        change coordinateToEuclidean (Q z)∈s.image
        rw [←eq]
        exact x.property)
  have non : ∃ z:B,|z.val.2|<H := by
    let a:A:=⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    obtain ⟨x,xe⟩:=horizontal r
    have ex : Q (a,0)=![r,0,0] := by
      funext i;fin_cases i <;> simp [Q,b,a,Complex.real_smul]
    have member : (a,0)∈B := ⟨x,congrArg coordinateToEuclidean (xe.trans ex.symm)⟩
    exact ⟨⟨(a,0),member⟩,by change |(0:ℝ)|<H; rwa [abs_zero]⟩
  obtain ⟨u,inc⟩:=compact_open_height_band_has_section B closed H (fun z eq => forbidden z (Or.inl eq))
    non (chart.mono (fun z hz => ⟨p z,fun bad => forbidden z (Or.inr ⟨hz,bad⟩),proj z,rfl⟩))
  let f:=fun z:A => (⟨(z,u z),(inc z).1⟩:B)
  have cf : Continuous f := (continuous_id.prodMk u.continuous).subtype_mk _
  let δ:C(A,s.image):=⟨p ∘ f,cp.comp cf⟩
  exact forbid r far δ (fun z => proj (f z))
end
end TwoAxisHelicoid.Paper
