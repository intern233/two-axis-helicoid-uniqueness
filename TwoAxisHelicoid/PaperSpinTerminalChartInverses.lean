import TwoAxisHelicoid.PaperSpinCompactTerminalPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

theorem spinTerminalSource_infinity (g:ℕ):(SpinOddBranchModel.standardReal g).infinity∈spinTerminalSource g:=by
  change OnePoint.infty ∉ OnePoint.some '' _
  simp

theorem spinTerminalTarget_infinity (g:ℕ):SpinRiemannSphere.infinity∈spinTerminalTarget g:=by
  change OnePoint.infty ∉ OnePoint.some '' _
  simp

theorem spinTerminalRead_maps (g:ℕ) :MapsTo (spinTerminalCompactRead g) (spinTerminalSource g) (spinTerminalTarget g) :=by
  intro p
  cases p using OnePoint.rec with
  | infty=>exact fun _=>spinTerminalTarget_infinity g
  | coe q=>exact fun hp=>(spinTerminalTarget_finite g _).mpr ((spinTerminalChartFinite g).into q ((spinTerminalSource_finite g q).mp hp))

theorem spinTerminalInverse_maps (g:ℕ) :MapsTo (spinTerminalCompactInverse g) (spinTerminalTarget g) (spinTerminalSource g) :=by
  let P:=spinTerminalChartFinite g
  intro p
  cases p using OnePoint.rec with
  | infty=>exact fun _=>spinTerminalSource_infinity g
  | coe z=>
    intro hz
    have b:z∈P.base:=(spinTerminalTarget_finite g z).mp hz
    change P.point z∈spinTerminalSource g
    rw [P.point_inside b]
    exact (spinTerminalSource_finite g _).mpr (P.lands z b)

theorem spinTerminalRead_left (g:ℕ):LeftInvOn (spinTerminalCompactInverse g) (spinTerminalCompactRead g) (spinTerminalSource g):=by
  let P:=spinTerminalChartFinite g
  intro p
  cases p using OnePoint.rec with
  | infty=>exact fun _=>rfl
  | coe q=>
    intro h
    have inside:q∈P.locus:=(spinTerminalSource_finite g q).mp h
    change P.point (P.read q.val)=(SpinOddBranchModel.standardReal g).incl q
    exact (P.point_inside (P.into q inside)).trans (congrArg (SpinOddBranchModel.standardReal g).incl (Subtype.ext (P.recover q inside)))

theorem spinTerminalRead_right (g:ℕ):RightInvOn (spinTerminalCompactInverse g) (spinTerminalCompactRead g) (spinTerminalTarget g):=by
  let P:=spinTerminalChartFinite g
  intro p
  cases p using OnePoint.rec with
  | infty=>exact fun _=>rfl
  | coe z=>
    intro hz
    have b:z∈P.base:=(spinTerminalTarget_finite g z).mp hz
    change spinTerminalCompactRead g (P.point z)=SpinRiemannSphere.finite z
    rw [P.point_inside b]
    exact congrArg SpinRiemannSphere.finite (P.section_eq z b)

theorem spin_complex_germ_via_coordinates {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (f:Y→Z) (d:OpenPartialHomeomorph Y ℂ) (e:OpenPartialHomeomorph Z ℂ)
    (hd:d∈IsManifold.maximalAtlas Cp ω Y) (he:e∈IsManifold.maximalAtlas Cp ω Z) {x:Y}
    (hx:x∈d.source) {h:ℂ→ℂ} (hol:AnalyticAt ℂ h (d x)) (inTarget:h (d x)∈e.target)
    (germ:∀ᶠ w in 𝓝 (d x), f (d.symm w)=e.symm (h w)):ContMDiffAt Cp Cp ω f x:=by
  have sm:=((contMDiffAt_symm_of_mem_maximalAtlas he inTarget).comp (d x) hol.contDiffAt.contMDiffAt).comp x
    (contMDiffAt_of_mem_maximalAtlas hd hx)
  apply sm.congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds hx,(d.continuousAt hx) germ] with p hp ep
  change f p=e.symm (h (d p))
  rw [←ep,d.left_inv hp]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminalRead_left
#print axioms TwoAxisHelicoid.Paper.spinTerminalRead_right
#print axioms TwoAxisHelicoid.Paper.spin_complex_germ_via_coordinates
