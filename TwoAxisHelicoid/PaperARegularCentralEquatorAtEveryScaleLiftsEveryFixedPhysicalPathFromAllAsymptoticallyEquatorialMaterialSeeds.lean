import TwoAxisHelicoid.PaperEveryFixedPhysicalPathInARegularFlatLevelHasUniformActualSeededNormalLifts
import TwoAxisHelicoid.PaperOriginalScalesShareRegularPuncturedEquator
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- All-scale regularity only on the punctured equator suffices for lifting
any one fixed path, even with winding.  The seed distance and the scale
are both uniform, with no normal or curvature hypotheses away from it. -/
theorem all_scale_regular_central_equator_gives_uniform_exact_original_sheets_along_any_fixed_path
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(common:HasRegularCentralBlowdownEquator s m)
    (β:C(unitInterval,E3))(plane:∀t,inner ℝ (β t) m=0 ∧ β t≠0):
    let Z:=fun (a:ℝ) (q:s.carrier)=>a • coordinateToEuclidean (s.position q)
    ∀ε>0,∃η>0,∃d>0,∀a:ℝ,0<a→a<η→∀b:ℝ,|b|<d→β 0+b • m∈range (Z a)→
      ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ β t+g t • m∈range (Z a):=by
  intro Z ε ep
  let good:=fun a b:ℝ=>∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ β t+g t • m∈range (Z a)
  change ∃η>0,∃d>0,∀a:ℝ,0<a→a<η→∀b:ℝ,|b|<d→β 0+b • m∈range (Z a) → good a b
  by_contra! bad
  let u:=fun n:ℕ=>1/((n:ℝ)+1)
  have pos(n:ℕ):0<u n:=by dsimp [u];positivity
  have zero:Tendsto u atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ap small b low seed fail using fun i:ℕ=>bad (u i) (pos i) (u i) (pos i)
  have shr:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) zero
  have bshr:Tendsto (fun i=>|b i|) atTop (𝓝 0):=squeeze_zero (fun _=>abs_nonneg _) (fun i=>(low i).le) zero
  obtain ⟨φ,P,L,l,A,mono,finer,reg,hits,outside,flat,pzero⟩:=common a ap shr
  have off(t:unitInterval):inner ℝ (β t) m=0 ∧ β t∉P:=⟨(plane t).1,fun h=>(plane t).2 (pzero _ h (plane t).1)⟩
  obtain ⟨δ,dp,localLift⟩:=actual_original_normal_fibers_lift_any_prescribed_physical_path_of_one_regular_flat_level
    s N nc unit orth finer A reg hits outside flat β off ε ep
  have near:∀ᶠ j in (l:Filter ℕ),|b (φ j)|<δ:=((bshr.comp mono.tendsto_atTop).mono_left finer).eventually_lt_const dp
  obtain ⟨j,hj,sj⟩:=(localLift.and near).exists
  exact fail (φ j) (hj (b (φ j)) sj (seed (φ j)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_scale_regular_central_equator_gives_uniform_exact_original_sheets_along_any_fixed_path
