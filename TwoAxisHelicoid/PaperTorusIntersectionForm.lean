import TwoAxisHelicoid.PaperTorusGeometricGenerators

/-! The symmetric, alternating, nondegenerate bilinear form on actual
singular H₁. Its matrix is counted from actual transverse torus circles and
disjoint parallel perturbations. Arbitrary transverse point-count invariance
is a separate result and is not asserted by this file. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology
set_option maxHeartbeats 1500000
variable (L : PeriodPair)

def torusSingularIntersectionBilinear :
    LinearMap.BilinForm (ZMod 2) (torusSingularH1 L) where
  toFun a := {
    toFun := torusHomologyIntersectionCoordinates L a
    map_add' := by
      intro b c
      simp only [torusHomologyIntersectionCoordinates,torusIntersectionModTwo,map_add,
        Prod.fst_add,Prod.snd_add]
      ring
    map_smul' := by
      intro r b
      rcases zmod_two_cases r with rfl | rfl <;>
        simp [torusHomologyIntersectionCoordinates,torusIntersectionModTwo] }
  map_add' := by
    intro a b
    ext c
    change torusHomologyIntersectionCoordinates L (a+b) c=
      torusHomologyIntersectionCoordinates L a c+torusHomologyIntersectionCoordinates L b c
    simp only [torusHomologyIntersectionCoordinates,torusIntersectionModTwo,map_add,
      Prod.fst_add,Prod.snd_add]
    ring
  map_smul' := by
    intro r a
    ext b
    change torusHomologyIntersectionCoordinates L (r • a) b=
      r • torusHomologyIntersectionCoordinates L a b
    rcases zmod_two_cases r with rfl | rfl <;>
      simp [torusHomologyIntersectionCoordinates,torusIntersectionModTwo]

theorem torusSingularIntersectionBilinear_symmetric (a b : torusSingularH1 L) :
    torusSingularIntersectionBilinear L a b=torusSingularIntersectionBilinear L b a := by
  change torusHomologyIntersectionCoordinates L a b=torusHomologyIntersectionCoordinates L b a
  unfold torusHomologyIntersectionCoordinates torusIntersectionModTwo
  ring

theorem torusSingularIntersectionBilinear_alternating (a : torusSingularH1 L) :
    torusSingularIntersectionBilinear L a a=0 := by
  change torusHomologyIntersectionCoordinates L a a=0
  unfold torusHomologyIntersectionCoordinates torusIntersectionModTwo
  ring_nf
  simp [show (2:ZMod 2)=0 from by decide]

theorem torusSingularIntersectionBilinear_nondegenerate (a : torusSingularH1 L)
    (h : ∀ b,torusSingularIntersectionBilinear L a b=0) : a=0 := by
  have h0 := h ((torusSingularH1Equiv L).symm (1,0))
  have h1 := h ((torusSingularH1Equiv L).symm (0,1))
  change torusHomologyIntersectionCoordinates L a _=0 at h0 h1
  simp only [torusHomologyIntersectionCoordinates,torusIntersectionModTwo,
    LinearEquiv.apply_symm_apply,mul_zero,mul_one,zero_add,add_zero] at h0 h1
  apply (torusSingularH1Equiv L).injective
  simpa only [map_zero] using Prod.ext h1 h0

theorem torusSingularIntersectionBilinear_geometric_generators (z : ℂ) (i j : Fin 2) :
    torusSingularIntersectionBilinear L (torusH1Generator L i) (torusH1Generator L j)=
      (torusGeometricGeneratorCount L z i j : ZMod 2) :=
  torusHomologyIntersection_all_generators_geometric L z i j

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusSingularIntersectionBilinear
#print axioms TwoAxisHelicoid.Paper.torusSingularIntersectionBilinear_nondegenerate
#print axioms TwoAxisHelicoid.Paper.torusSingularIntersectionBilinear_geometric_generators
