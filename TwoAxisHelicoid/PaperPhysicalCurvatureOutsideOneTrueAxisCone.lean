import TwoAxisHelicoid.PaperOneTrueAxisForAllRawSingularities
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped RealInnerProductSpace Manifold ContDiff
/-- Every prescribed positive angular exclusion around one fixed true material
axis gives scale-invariant curvature control on the actual original surface.
The axis is chosen once, before the angular aperture and the physical points. -/
theorem no_fill_original_curvature_bounded_outside_every_cone_of_one_true_axis
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀ε:ℝ, 0<ε → ∃C>0,∃R>0,∀q:s.carrier,R≤‖X q‖ →
        ε * ‖X q‖ ≤ ‖X q-inner ℝ (X q) m • m‖ →
          ‖X q‖*surfaceCurvatureScale s.position q≤C:=by
  intro X
  obtain ⟨m,axis,lim,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity
    s hs normal hS no horizontal vertical
  refine ⟨m,axis,lim,?_⟩
  intro ε ep
  let K:Set E3:={x | ε≤‖x-inner ℝ x m • m‖}
  have cont:Continuous (fun x:E3=>‖x-inner ℝ x m • m‖):=by fun_prop
  have closed:IsClosed K:=isClosed_le continuous_const cont
  rcases closed_directions_have_uniform_decay_or_a_raw_unit_singularity s K closed with
    ⟨C,cp,R,rp,bound⟩ | ⟨a,P,L,l,_,sh,_,_,origin,_,finer,blowup,regular,hits,outside,⟨A⟩,z,sz,kz,_⟩
  · refine ⟨C,cp,R,rp,?_⟩
    intro q far cone
    apply bound q far
    change ε≤‖‖X q‖⁻¹ • X q - inner ℝ (‖X q‖⁻¹ • X q) m • m‖
    have pos:0<‖X q‖:=rp.trans_le far
    rw [real_inner_smul_left, mul_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_eq_div]
    exact (le_div_iff₀ pos).2 cone
  · have pos: z=inner ℝ z m • m:=(all a sh finer A origin blowup regular hits outside).2 z sz |>.1
    change ε≤‖z-inner ℝ z m • m‖ at kz
    rw [sub_eq_zero.mpr pos,norm_zero] at kz
    exact (ep.not_ge kz).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_original_curvature_bounded_outside_every_cone_of_one_true_axis
