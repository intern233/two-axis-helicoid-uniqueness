import TwoAxisHelicoid.PaperSpinQuarticBoundaryCircles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Complex
open scoped ContDiff Manifold

theorem spinQuartic_outer_sphere_exact {k:ℝ} (hk:1<k):
    spinPlanarOuterDif hk '' sphere (0:ℂ) (Real.sqrt k)={z:ℂ | spinPlanarMorseHeight z=k*(k-1)}:=by
  obtain ⟨u,rg,act⟩:=spinQuartic_outer_circle hk
  obtain ⟨_,sur,_,_⟩:=spinRoundCircleMap_properties (Real.sqrt k) (Real.sqrt_pos.mpr (by linarith:0<k))
  rw [←rg,←sur,←range_comp]
  exact congrArg range (funext fun q=>(act q).symm)

theorem spinQuartic_inner_sphere_exact (b:Bool) {r:ℝ} (rp:0<r) (rs:r<1/2):
    spinPlanarInnerChart b '' sphere (0:ℂ) r={z:ℂ | 0<spinMorseArmSign b*z.im ∧ spinPlanarMorseHeight z=r^2-1/4}:=by
  obtain ⟨u,rg,act⟩:=spinQuartic_inner_circle b rp rs
  obtain ⟨_,sur,_,_⟩:=spinRoundCircleMap_properties r rp
  rw [←rg,←sur,←range_comp]
  exact congrArg range (funext fun q=>(act q).symm)

theorem spinQuartic_inner_spheres_exact {r:ℝ} (rp:0<r) (rs:r<1/2):
    (⋃b:Bool,spinPlanarInnerChart b '' sphere (0:ℂ) r)={z:ℂ | spinPlanarMorseHeight z=r^2-1/4}:=by
  ext z
  simp only [spinQuartic_inner_sphere_exact _ rp rs,mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro ⟨b,_,eq⟩;exact eq
  · intro eq
    have nz:z.im≠0:=by
      intro zi
      simp [spinPlanarMorseHeight,zi] at eq
      nlinarith [sq_nonneg z.re,(sq_lt_sq₀ rp.le (by norm_num:0≤(1/2:ℝ))).mpr rs]
    rcases lt_or_gt_of_ne nz with lo|hi
    · exact ⟨false,by simpa [spinMorseArmSign] using lo,eq⟩
    · exact ⟨true,by simpa [spinMorseArmSign] using hi,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuartic_inner_spheres_exact
