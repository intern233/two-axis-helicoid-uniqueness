import TwoAxisHelicoid.PaperHomologyLoopGeneration
import TwoAxisHelicoid.PaperTopologicalSphereSimplyConnected
import TwoAxisHelicoid.PaperSimplyConnectedSpinParity
import TwoAxisHelicoid.PaperOpenPlaneSpin
import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicAtlas
import TwoAxisHelicoid.ProvedPlaneUniformization
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Actual winding on all embedded curves of a topological sphere, and its spin parity. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Bundle
open scoped Manifold Topology ContDiff BigOperators
set_option maxHeartbeats 2400000

private theorem circle_embedding_omits {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (u : C(OrientationCircle,Y)) (e : IsEmbedding u) : ∃ p : Y, p ∉ range u := by
  by_contra! hu
  let T := e.toHomeomorphOfSurjective hu
  let _ : SimplyConnectedSpace OrientationCircle := T.toHomotopyEquiv.simplyConnectedSpace
  let f := AddCircle.windingNumberIso (0 : OrientationCircle)
  have h : (Multiplicative.ofAdd (0:ℤ))=Multiplicative.ofAdd 1 := by
    exact f.surjective.subsingleton.elim _ _
  exact (zero_ne_one : (0:ℤ) ≠ 1) (show (0:ℤ)=1 from h)

private theorem sphere_puncture_homeomorph {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (T : Y ≃ₜ OnePoint ℂ) (p : Y) :
    Nonempty ({x : Y // x ≠ p} ≃ₜ ℂ) := by
  have move (a : OnePoint ℂ) : ∃ k : OnePoint ℂ ≃ₜ OnePoint ℂ, k a=OnePoint.infty := by
    induction a using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _,rfl⟩
    | coe a => exact ⟨onePointPlaneChartChange a,onePointPlaneChartChange_at a⟩
  obtain ⟨k,hk⟩ := move (T p)
  let H := T.trans k
  have hs : H p=OnePoint.infty := hk
  let A : {x : Y // x≠p} ≃ₜ {w : OnePoint ℂ // w≠OnePoint.infty} :=
    H.subtype (fun x => by rw [← hs,H.injective.ne_iff])
  exact ⟨A.trans (onePointFiniteHomeomorph ℂ).symm⟩

section Curves
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

/-- Every embedded regular curve has trivial spin quadratic value on a surface topologically
homeomorphic to the plane, for its actual given complex structure and its actual spin line. -/
theorem topological_plane_curve_spin_zero (T : Y ≃ₜ ℂ)
    (u : C(OrientationCircle,Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E μ hμ u smooth regular=0 := by
  obtain ⟨f,hinj,hhol⟩ := topological_plane_univalent_of_compact_coordinates T
    (topological_plane_has_compact_coordinates T)
  obtain ⟨S,D,_⟩ := biholomorphic_coordinate_range hinj (univalent_surface_local_biholomorphism hhol hinj)
  let F := D.symm
  let Ep := BiholomorphicSpinPullbackFiber F E
  let μp := surfaceSpinPullbackTotal F E μ
  let hp := paper_definition_8_1_part_2 F E μ hμ
  let uS : C(OrientationCircle,S) := (⟨D,D.continuous⟩ : C(Y,S)).comp u
  have embS : IsEmbedding uS := D.toHomeomorph.isEmbedding.comp embedded
  obtain ⟨ss,rs,_⟩ := paper_lemma_8_2_part_5_general_surface_curve D Ep μp hp u smooth regular
  change ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uS (t : OrientationCircle)) at ss
  change ∀ t : ℝ, surfaceCurveVelocity uS t ≠ 0 at rs
  obtain ⟨sback,rback,back⟩ := paper_lemma_8_2_part_5_general_surface_curve F E μ hμ uS ss rs
  let ub : C(OrientationCircle,Y) := (⟨F,F.continuous⟩ : C(S,Y)).comp uS
  change surfaceCurveSpinValue Ep μp hp uS ss rs=surfaceCurveSpinValue E μ hμ ub sback rback at back
  have ubEq : ub=u := by ext t; exact D.symm_apply_apply _
  have corr {v : C(OrientationCircle,Y)} (heq : v=u) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1
      (fun t : ℝ => v (t : OrientationCircle))) (rv : ∀ t : ℝ, surfaceCurveVelocity v t ≠ 0) :
      surfaceCurveSpinValue E μ hμ v sv rv = surfaceCurveSpinValue E μ hμ u smooth regular := by
    cases heq; rfl
  rw [← corr ubEq sback rback,← back]
  rw [← paper_definition_8_1_part_4_open_plane S Ep μp hp uS embS ss rs]
  let _ : ContractibleSpace Y := T.contractibleSpace
  let _ : SimplyConnectedSpace S := D.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=S)
  rw [Subsingleton.elim (geometricCircleHomologyClass uS) 0]
  exact map_zero (openPlaneSpinQuadratic S Ep μp hp).hom

/-- Every regular embedded circle on any Riemann surface topologically marked as a sphere
has actual quadratic winding value zero. -/
theorem sphereMarked_curve_spin_zero (T : Y ≃ₜ OnePoint ℂ)
    (u : C(OrientationCircle,Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    surfaceCurveSpinValue E μ hμ u smooth regular=0 := by
  let _ : T2Space Y := T.isEmbedding.t2Space
  let _ : SimplyConnectedSpace Y := sphereMarked_simplyConnected ⟨T⟩
  obtain ⟨p,hp⟩ := circle_embedding_omits u embedded
  let U : TopologicalSpace.Opens Y := ⟨{y | y≠p},isClosed_singleton.isOpen_compl⟩
  have inU (t : OrientationCircle) : u t ∈ U := fun h => hp ⟨t,h⟩
  let uU : C(OrientationCircle,U) := ⟨fun t => ⟨u t,inU t⟩,u.continuous.subtype_mk _⟩
  have embU : IsEmbedding uU :=
    (IsEmbedding.of_comp_iff (f := uU) IsEmbedding.subtypeVal).mp embedded
  have sU : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uU (t : OrientationCircle)) := by
    intro t
    rw [← contMDiffWithinAt_univ]
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U:=U) _ univ t).mp
      ((smooth t).contMDiffWithinAt)
  have rU : ∀ t : ℝ, surfaceCurveVelocity uU t ≠ 0 := regular
  have hres := paper_lemma_8_2_part_3_general_surface_curve U E μ hμ uU sU rU
  have hplane : Nonempty (U ≃ₜ ℂ) := sphere_puncture_homeomorph T p
  exact hres.trans (topological_plane_curve_spin_zero _ _ _ hplane.some uU embU sU rU)
end Curves

section Parity
variable {Y : Type} [TopologicalSpace Y]

/-- The intrinsic quadratic form on the actual mod-two singular homology of a marked
topological sphere. All its values are forced by the singleton homology group. -/
def sphereSpinQuadratic (_T : Y ≃ₜ OnePoint ℂ) (_c : geometricSingularH1 Y) : ZMod 2 := 0

theorem sphereSpinQuadratic_unique (T : Y ≃ₜ OnePoint ℂ) (q : geometricSingularH1 Y → ZMod 2)
    (hq : q 0=0) : q=sphereSpinQuadratic T := by
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=Y)
  funext c
  exact (congrArg q (Subsingleton.elim c 0)).trans hq

theorem sphereSpinQuadratic_polarity (T : Y ≃ₜ OnePoint ℂ)
    (pairing : geometricSingularH1 Y →ₗ[ZMod 2] geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2)
    (a b : geometricSingularH1 Y) :
    sphereSpinQuadratic T (a+b) = sphereSpinQuadratic T a+sphereSpinQuadratic T b+pairing a b := by
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=Y)
  rw [Subsingleton.elim b 0,map_zero]
  rfl

@[instance_reducible] private def sphereH1Fintype (T : Y ≃ₜ OnePoint ℂ) : Fintype (geometricSingularH1 Y) := by
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=Y)
  let _ := uniqueOfSubsingleton (0 : geometricSingularH1 Y)
  exact Fintype.ofSubsingleton 0

/-- The manuscript's normalized Gauss sum, over the actual homology group. -/
def sphereSpinArf (T : Y ≃ₜ OnePoint ℂ) : ℝ := by
  let _ := sphereH1Fintype T
  exact (Real.sqrt (Fintype.card (geometricSingularH1 Y)))⁻¹ *
    ∑ c : geometricSingularH1 Y, (-1 : ℝ)^(sphereSpinQuadratic T c).val

theorem sphereSpinArf_eq_one (T : Y ≃ₜ OnePoint ℂ) : sphereSpinArf T=1 := by
  classical
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=Y)
  let _ := uniqueOfSubsingleton (0 : geometricSingularH1 Y)
  let _ := sphereH1Fintype T
  simp [sphereSpinArf,sphereSpinQuadratic,Fintype.card_unique]

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE : FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

/-- The unique normalized quadratic form really has the given spin winding for every
smooth embedded regular representative, with no spin trivialization supplied. -/
theorem paper_definition_8_1_part_4_compact_sphere (T : Y ≃ₜ OnePoint ℂ)
    (u : C(OrientationCircle,Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    sphereSpinQuadratic T (geometricCircleHomologyClass u)=surfaceCurveSpinValue E μ hμ u smooth regular :=
  (sphereMarked_curve_spin_zero E μ hμ T u embedded smooth regular).symm

include hμ in
/-- For the original smooth spin line on any marked topological sphere, construct its
compatible holomorphic atlas, prove that all its true holomorphic sections vanish, and compare
their dimension with the normalized Gauss sum of the form above. -/
theorem paper_lemma_8_2_part_6_compact_sphere (T : Y ≃ₜ OnePoint ℂ) :
    ∃ fb : FiberBundle ℂ E, ∃ vb : (letI := fb; VectorBundle ℂ ℂ E),
      ∃ ha : (letI := fb; letI := vb; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)),
        ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fbE fb ∞ id ∧
        ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fb fbE ∞ id ∧
        (letI := fb; letI := vb; letI := ha;
          ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ ∧
          (∀ s : ContMDiffSection 𝓘(ℂ) ℂ ω E, s=0) ∧
          Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E)=0 ∧
          sphereSpinArf T = (-1:ℝ)^(Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E))) := by
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ : CompactSpace Y := T.symm.compactSpace
  obtain ⟨fb,vb,ha,hol,c₁,c₂,_,_⟩ := paper_surface_spin_holomorphic_atlas E μ hμ
  refine ⟨fb,vb,ha,c₁,c₂,?_⟩
  let _ := fb
  let _ := vb
  let _ := ha
  have hμ' : IsSurfaceSpinSquare E μ :=
    ⟨hμ.1,hμ.2.1,hμ.2.2.1,(complex_contMDiff_bundle_real hol).of_le le_top⟩
  obtain ⟨zero,dim⟩ := compact_simply_connected_spin_sections E μ hμ' hol
  exact ⟨hol,zero,dim,by rw [dim,pow_zero,sphereSpinArf_eq_one]⟩

end Parity
end TwoAxisHelicoid.Paper
