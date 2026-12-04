import TwoAxisHelicoid.PaperPhysicalFilledLeafStability
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet
import TwoAxisHelicoid.PaperTranslatedHarmonicJacobi
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every harmonic conformal disk on the filled double leaf has the
physical Jacobi stability inequality even when the disk contains a newly
filled point. The spatial constant used for centering is arbitrary. -/
theorem BlowdownRegularAtlas.actual_filled_double_supplies_harmonic_disk_stability
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (o:E3) :
    letI:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold hfiner regular reg
    ∀ F:RiemannUnitDisk→RemovableLeafPoint (A.leaf x) S,IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F →
      ∀ Z:ℂ→E3,(∀ q:RiemannUnitDisk,(F q).position-o=Z q) →
      (∀ z∈unitDiskOpen,HarmonicAt Z z) →
      (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) →
      (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) →
      ∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆unitDiskOpen→
        0≤∫ z,planeGradientSq v z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(v z)^2 := by
  classical
  let _:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold hfiner regular reg
  intro F loc Z eq harm iso zr v sv cv supp
  let lift:=fun z:ℂ=>if hz:z∈unitDiskOpen then (⟨z,hz⟩:RiemannUnitDisk) else ⟨0,mem_ball_self zero_lt_one⟩
  let G:=F ∘ lift
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S ∘ G
  let T:=fun z=>Z z+o
  have liftEq(z:ℂ)(hz:z∈unitDiskOpen):lift z=⟨z,hz⟩:=dite_eq_left hz
  have sG(z:ℂ)(hz:z∈unitDiskOpen):ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G z:=by
    apply (loc.contMDiff _).comp
    apply ContMDiffWithinAt.contMDiffAt _ (unitDiskOpen.isOpen.mem_nhds hz)
    apply (DifferentialGeometry.Manifold.contMDiffWithinAt_subtypeVal_comp_iff (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) unitDiskOpen lift unitDiskOpen z).mp
    apply contMDiffWithinAt_id.congr
    · intro w hw;exact congrArg Subtype.val (liftEq w hw)
    · exact congrArg Subtype.val (liftEq z hz)
  have germ(z:ℂ)(hz:z∈unitDiskOpen):Y=ᶠ[𝓝 z] surfaceCartesianEquiv ∘ T:=by
    filter_upwards [unitDiskOpen.isOpen.mem_nhds hz] with w hw
    change surfaceCartesianEquiv (F (lift w)).position=surfaceCartesianEquiv (Z w+o)
    rw [liftEq w hw,←eq ⟨w,hw⟩,sub_add_cancel]
  have spec(z:ℂ)(hz:z∈unitDiskOpen):(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z):=by
    have harmT:HarmonicAt T z:=(harm z hz).add (harmonicAt_const o)
    have dT:fderiv ℝ T z=fderiv ℝ Z z:=fderiv_add_const _
    obtain ⟨hT,cT⟩:=euclidean_coordinate_data_of_harmonic_conformal harmT (by rw [dT];exact iso z hz)
    have sm: DifferentiableAt ℝ T z:=harmT.1.differentiableAt (by norm_num)
    have d:fderiv ℝ (surfaceCartesianEquiv ∘ T) z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ T z):=
      (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z sm.hasFDerivAt).fderiv
    have deriv(j:Fin 3):fderiv ℝ (fun w=>Y w j) z=fderiv ℝ (fun w=>(surfaceCartesianEquiv ∘ T) w j) z:=((germ z hz).fun_comp (fun a:Fin 3→ℝ=>a j)).fderiv_eq
    refine ⟨fun j=>(harmonicAt_congr_nhds ((germ z hz).fun_comp (fun a:Fin 3→ℝ=>a j))).mpr (hT j),?_,?_⟩
    · unfold ConformalCoordinateDerivatives at cT ⊢
      simp_rw [deriv]
      exact cT
    · rw [(germ z hz).fderiv_eq,d,dT]
      exact surfaceCartesianEquiv.injective.comp (zr z hz)
  have est:0≤∫ z,planeGradientSq v z-jacobiPotentialDensity Y z*(v z)^2:=by
    by_contra! neg
    have con:ContinuousOn G (ball (0:ℂ) 1):=fun z hz=>(sG z hz).continuousAt.continuousWithinAt
    exact A.negative_filled_parameter_forces_single_sheet hN_cont hN_unit hN_perp hfiner regular hits outside reg
      zero_lt_one G con spec v sv cv supp neg p.position p.mem_leaf double
  convert est using 1
  apply integral_congr_ae
  exact .of_forall fun z=>by
    by_cases hz:z∈(unitDiskOpen:Set ℂ)
    · have ne:harmonicChartNormal Y=ᶠ[𝓝 z] harmonicChartNormal (surfaceCartesianEquiv ∘ T):=by
        filter_upwards [(germ z hz).eventuallyEq_nhds] with w H
        simp only [harmonicChartNormal,planePartial,H.fderiv_eq]
      have e1:jacobiPotentialDensity Y z=jacobiPotentialDensity (surfaceCartesianEquiv ∘ T) z:=by
        simp only [jacobiPotentialDensity,planePartial,ne.fderiv_eq]
      have translate:(fun w=>(surfaceCartesianEquiv ∘ T) w-surfaceCartesianEquiv o)=surfaceCartesianEquiv ∘ Z:=by
        funext w;change surfaceCartesianEquiv (Z w+o)-surfaceCartesianEquiv o=surfaceCartesianEquiv (Z w)
        rw [map_add,add_sub_cancel_right]
      have e2:jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)=jacobiPotentialDensity (surfaceCartesianEquiv ∘ T):=by
        rw [←translate];exact (normal_and_jacobi_density_invariant_under_translation _ _).2
      change _=_-jacobiPotentialDensity Y z*(v z)^2
      rw [e2,e1]
    · have n:z∉tsupport v:=fun h=>hz (supp h)
      simp [image_eq_zero_of_notMem_tsupport n]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_filled_double_supplies_harmonic_disk_stability
