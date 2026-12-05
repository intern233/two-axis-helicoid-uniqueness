import TwoAxisHelicoid.PaperTheTwoTrueReflectionLociInTheAffineRhombicPunctureAreExactlyTheOrthogonalDiameters
import TwoAxisHelicoid.PaperTheAffineMarkedTorusCoordinateIsAnActualHolomorphicPunctureOnTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex Matrix
open scoped Topology ContDiff Manifold
/-- In one genuine holomorphic puncture chart of the given induced structure,
the whole horizontal and vertical fixed lines are exactly the real and
imaginary diameters throughout a deleted neighborhood. -/
theorem the_two_original_material_axes_are_exactly_the_two_orthogonal_diameters_near_the_genuine_puncture
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∃(D:PuncturedComplexEnd M)(ρ:ℝ),D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ 0<ρ ∧ ρ≤D.radius ∧
    ∀p∈D.coord.source,‖D.coord p‖<ρ →
      ((p:E3)∈x1Axis ↔ (D.coord p).im=0) ∧ ((p:E3)∈x3Axis ↔ (D.coord p).re=0):=by
  let _:=S
  let _:=hS.1
  let _ : LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ M
  obtain ⟨E,hE,t,ht,J,f,g,mf,mg,hol,inv,z0,rf,rg⟩:=
    every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking hm normal hS ax az
  let b:M:=⟨coordinateToEuclidean ![(0:ℝ),0,0],ax ⟨0,rfl⟩⟩
  obtain ⟨D,hD,proj⟩:=the_finite_surface_has_a_holomorphic_puncture_in_the_very_affine_coordinate_of_its_pointed_marking b E hE J z0 hol inv
  obtain ⟨r,rp,loc⟩:=near_the_marked_rhombic_origin_the_two_fixed_loci_are_precisely_the_real_and_imaginary_diameters ht
  refine ⟨D,min r D.radius,hD,lt_min rp D.radius_pos,min_le_right _ _,?_⟩
  intro p hp small
  have fixed (j:M≃ₜM)(T:PeriodTorus (rhombicPeriodPair t ht)→PeriodTorus (rhombicPeriodPair t ht))
      (ref:∀q,J (j.onePointCongr q)=T (J q)):
      j p=p ↔ T (J (p:OnePoint M))=J (p:OnePoint M):=by
    rw [←ref]
    exact ⟨fun eq=>congrArg (fun x:M=>J (x:OnePoint M)) eq,fun eq=>OnePoint.coe_injective (J.injective eq)⟩
  have xfix:(p:E3)∈x1Axis ↔ f p=p:=by
    constructor
    · rintro ⟨u,eq⟩
      apply Subtype.ext
      apply surfaceCartesianEquiv.injective
      change WithLp.ofLp (f p:E3)=WithLp.ofLp (p:E3)
      rw [mf,←eq]
      funext i
      fin_cases i <;> simp [halfTurnX]
    · intro eq
      have q:=mf p
      rw [eq] at q
      obtain ⟨v,ev⟩:=(halfTurnX_fixed_iff _).mp q.symm
      exact ⟨v,congrArg coordinateToEuclidean ev⟩
  have zfix:(p:E3)∈x3Axis ↔ g p=p:=by
    constructor
    · rintro ⟨u,eq⟩
      apply Subtype.ext
      apply surfaceCartesianEquiv.injective
      change WithLp.ofLp (g p:E3)=WithLp.ofLp (p:E3)
      rw [mg,←eq]
      funext i
      fin_cases i <;> simp [halfTurnZ]
    · intro eq
      have q:=mg p
      rw [eq] at q
      refine ⟨(p:E3) 2,?_⟩
      apply PiLp.ext
      intro i
      have r0:=congrFun q 0
      have r1:=congrFun q 1
      change (p:E3) 0= -(p:E3) 0 at r0
      change (p:E3) 1= -(p:E3) 1 at r1
      fin_cases i
      · change (0:ℝ)=(p:E3) 0;linarith
      · change (0:ℝ)=(p:E3) 1;linarith
      · rfl
  obtain ⟨fh,fv⟩:=loc _ (mem_ball_zero_iff.mpr (small.trans_le (min_le_left _ _)))
  rw [proj p hp] at fh fv
  exact ⟨xfix.trans ((fixed f _ rf).trans fh),zfix.trans ((fixed g _ rg).trans fv)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_original_material_axes_are_exactly_the_two_orthogonal_diameters_near_the_genuine_puncture
