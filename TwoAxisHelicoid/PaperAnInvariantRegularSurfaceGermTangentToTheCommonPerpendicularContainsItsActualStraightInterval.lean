import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.RegularGraphCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology ContDiff Matrix
/-- A regular parametrized surface germ invariant under the half-turn
about the second coordinate axis contains a full interval of that
straight axis when its axis direction belongs to the tangent plane. -/
theorem a_halfturn_invariant_regular_surface_germ_tangent_to_its_axis_contains_the_actual_line_germ
    {X:ℂ→Fin 3→ℝ}{t:ℝ}(center:X 0=![0,t,0])
    (smooth:ContDiffAt ℝ 2 X 0)(reg:Injective (fderiv ℝ X 0))
    (tangent:(![0,1,0]:Fin 3→ℝ)∈(fderiv ℝ X 0).range)
    (symm:∀W∈𝓝 (0:ℂ),∀ᶠ z in 𝓝 (0:ℂ),halfTurnY (X z)∈X '' W):
    ∀W∈𝓝 (0:ℂ),∀ᶠ u in 𝓝 t,(![0,u,0]:Fin 3→ℝ)∈X '' W:=by
  let axis:=fun u:ℝ=>(![0,u,0]:Fin 3→ℝ)
  obtain ⟨i,j,_,minor⟩:=regular_immersion_coordinate_minor _ reg
  let π:=spatialGraphProjection i j
  let f:=π ∘ X
  let D:=π.comp (fderiv ℝ X 0)
  have inj:Injective D:=spatialGraphProjection_injective _ _ _ minor
  let B:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have sf:ContDiffAt ℝ 2 f 0:=π.contDiff.contDiffAt.comp 0 smooth
  have df:HasFDerivAt f (B:ℂ→L[ℝ]ℂ) 0:=π.hasFDerivAt.comp 0 (smooth.differentiableAt two_ne_zero).hasFDerivAt
  let e:=sf.toOpenPartialHomeomorph f df two_ne_zero
  have src:(0:ℂ)∈e.source:=sf.mem_toOpenPartialHomeomorph_source df two_ne_zero
  have fixed(v:Fin 3→ℝ)(u:ℝ)(h:π v=π (axis u)):π (halfTurnY v)=π (axis u):=by
    have coord(k:Fin 3)(val:v k=axis u k):halfTurnY v k=axis u k:=by
      have c:k=0 ∨ k=1 ∨ k=2:=by omega
      rcases c with h|h|h <;> subst k <;> simp [axis,halfTurnY] at val ⊢ <;> assumption
    exact Complex.ext (coord i (congrArg Complex.re h)) (coord j (congrArg Complex.im h))
  have non:π (axis 1)≠0:=by
    rintro zero
    obtain ⟨w,hw⟩:=tangent
    change fderiv ℝ X 0 w=axis 1 at hw
    have eq:D w=0:=by change π (fderiv ℝ X 0 w)=0;rw [hw];exact zero
    have w0:=inj (eq.trans D.map_zero.symm)
    rw [w0,map_zero] at hw
    have bad:=congrFun hw 1
    change (0:ℝ)=1 at bad
    norm_num at bad
  have caxis:Continuous axis:=continuous_pi fun k=>by fin_cases k <;> first | exact continuous_const | exact continuous_id
  have j0:e 0=π (axis t):=congrArg π center
  have toward:Tendsto (fun u=>π (axis u)) (𝓝 t) (𝓝 (e 0)):=by
    rw [j0]
    exact (π.continuous.comp caxis).continuousAt.tendsto
  let Z:=fun u=>e.symm (π (axis u))
  have z0:Tendsto Z (𝓝 t) (𝓝 0):=(e.tendsto_symm src).comp toward
  intro W wh
  filter_upwards [toward.eventually (e.open_target.mem_nhds (e.map_source src)),z0.eventually wh,
    z0.eventually (symm e.source (e.open_source.mem_nhds src))] with u valid zin reflected
  have zsrc:Z u∈e.source:=e.map_target valid
  have proj:π (X (Z u))=π (axis u):=e.right_inv valid
  obtain ⟨w,ws,wx⟩:=reflected
  have pr:e w=e (Z u):=by
    change π (X w)=π (X (Z u))
    rw [wx,proj,fixed _ _ proj]
  have hfix:X (Z u)=halfTurnY (X (Z u)):=e.injOn ws zsrc pr ▸ wx
  have halfFixed(v:Fin 3→ℝ)(eq:v=halfTurnY v):v=axis (v 1):=by
    have l:=congrFun eq 0
    have r:=congrFun eq 2
    change v 0= -v 0 at l
    change v 2= -v 2 at r
    ext k
    fin_cases k
    · change v 0=0;linarith
    · rfl
    · change v 2=0;linarith
  have ax:=halfFixed _ hfix
  have mult(v:ℝ):axis v=v • axis 1:=by funext k;fin_cases k <;> simp [axis]
  have pu:((X (Z u)) 1) • π (axis 1)=u • π (axis 1):=by
    conv_lhs at proj => rw [ax]
    simpa only [mult ((X (Z u)) 1),mult u,map_smul] using proj
  have val:(X (Z u)) 1=u:=(smul_left_injective ℝ non) pu
  exact ⟨Z u,zin,ax.trans (congrArg axis val)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_halfturn_invariant_regular_surface_germ_tangent_to_its_axis_contains_the_actual_line_germ
