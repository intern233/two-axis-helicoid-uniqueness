import TwoAxisHelicoid.PaperSpinTerminalChartInverses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

theorem spinTerminalRead_finite_hol (g:ℕ) (q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S)
    (hq:q∈(spinTerminalChartFinite g).locus):
    ContMDiffAt Cp Cp ω (spinTerminalCompactRead g) ((SpinOddBranchModel.standardReal g).incl q):=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinTerminalChartFinite g
  have src:B.incl q∈P.chart.source:=⟨q,hq,rfl⟩
  have hs:=P.chart.contMDiffOn_toFun.contMDiffAt (P.chart.open_source.mem_nhds src)
  have h:ContMDiffAt Cp Cp ω SpinRiemannSphere.plane.symm (P.chart (B.incl q)):=
    contMDiffAt_symm_of_mem_maximalAtlas SpinRiemannSphere.plane_maximal (mem_univ _)
  apply (h.comp (B.incl q) hs).congr_of_eventuallyEq
  filter_upwards [P.chart.open_source.mem_nhds src] with p hp
  obtain ⟨a,_,rfl⟩:=hp
  rfl

theorem spinTerminalInverse_finite_hol (g:ℕ) (z:ℂ) (hz:z∈(spinTerminalChartFinite g).base):
    ContMDiffAt Cp Cp ω (spinTerminalCompactInverse g) (SpinRiemannSphere.finite z):=by
  let P:=spinTerminalChartFinite g
  let d:=SpinRiemannSphere.plane
  have src:SpinRiemannSphere.finite z∈d.source:=⟨z,mem_univ _,rfl⟩
  have read:=contMDiffAt_of_mem_maximalAtlas SpinRiemannSphere.plane_maximal src
  apply ((P.point_analytic hz).comp (SpinRiemannSphere.finite z) read).congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds src] with p hp
  obtain ⟨a,_,rfl⟩:=hp
  rfl

theorem spinTerminalRead_infinity_hol (g:ℕ):
    ContMDiffAt Cp Cp ω (spinTerminalCompactRead g) (SpinOddBranchModel.standardReal g).infinity:=by
  let B:=SpinOddBranchModel.standardReal g
  apply spin_complex_germ_via_coordinates _ B.atInfinity SpinRiemannSphere.pole B.infinityChart_maximal
    SpinRiemannSphere.pole_maximal B.infinity_chart_domain (spinTerminalInfinityRead_normalized g).1
  · exact ⟨mem_univ _,mem_univ _⟩
  · exact spinTerminal_compact_germ g

theorem spinTerminalInverse_infinity_hol (g:ℕ):
    ContMDiffAt Cp Cp ω (spinTerminalCompactInverse g) SpinRiemannSphere.infinity:=by
  let B:=SpinOddBranchModel.standardReal g
  let d:=SpinRiemannSphere.pole
  have origin:d SpinRiemannSphere.infinity=0:=by change SpinRiemannSphere.plane (SpinRiemannSphere.inversion SpinRiemannSphere.infinity)=0;rw [SpinRiemannSphere.inversion_infty];rfl
  have za:(0:ℂ)∈B.atInfinity.target:=B.atInfinity.map_source B.infinity_chart_domain
  have zb:B.atInfinity.symm 0=B.infinity:=B.atInfinity.left_inv B.infinity_chart_domain
  obtain ⟨k,kh,k0,kinv⟩:=spin_local_normalized_analytic_inverse (spinTerminalInfinityRead_normalized g).1
    (spinTerminalInfinityRead_normalized g).2.1 (spinTerminalInfinityRead_normalized g).2.2
  apply spin_complex_germ_via_coordinates _ d B.atInfinity SpinRiemannSphere.pole_maximal B.infinityChart_maximal (x:=SpinRiemannSphere.infinity)
    ((SpinRiemannSphere.pole_source _).mpr (OnePoint.infty_ne_coe 0)) (h:=k)
  · rw [origin];exact kh
  · rw [origin,k0];exact za
  · rw [origin]
    have ck:Tendsto k (𝓝 0) (𝓝 0):=by simpa only [k0] using kh.continuousAt.tendsto
    have cb:Tendsto B.atInfinity.symm (𝓝 0) (𝓝 B.infinity):=by
      simpa only [zb] using (B.atInfinity.continuousAt_symm za).tendsto
    filter_upwards [ck (spinTerminal_compact_germ g),kinv,(cb.comp ck) ((spinTerminal_open g).1.mem_nhds (spinTerminalSource_infinity g))] with s eq er hs
    change spinTerminalCompactInverse g (d.symm s)=B.atInfinity.symm (k s)
    change spinTerminalCompactRead g (B.atInfinity.symm (k s))=d.symm (spinTerminalInfinityRead g (k s)) at eq
    rw [er] at eq
    rw [←eq]
    exact spinTerminalRead_left g hs

def spinTerminalSphereChart (g:ℕ):PartialDiffeomorph Cp Cp (SpinOddBranchModel.standardReal g).Curve SpinRiemannSphere ω where
  toFun:=spinTerminalCompactRead g
  invFun:=spinTerminalCompactInverse g
  source:=spinTerminalSource g
  target:=spinTerminalTarget g
  map_source':=spinTerminalRead_maps g
  map_target':=spinTerminalInverse_maps g
  left_inv':=spinTerminalRead_left g
  right_inv':=spinTerminalRead_right g
  open_source:=(spinTerminal_open g).1
  open_target:=(spinTerminal_open g).2
  contMDiffOn_toFun:=by
    intro p hp
    cases p using OnePoint.rec with
    | infty=>exact (spinTerminalRead_infinity_hol g).contMDiffWithinAt
    | coe q=>exact (spinTerminalRead_finite_hol g q ((spinTerminalSource_finite g q).mp hp)).contMDiffWithinAt
  contMDiffOn_invFun:=by
    intro p hp
    cases p using OnePoint.rec with
    | infty=>exact (spinTerminalInverse_infinity_hol g).contMDiffWithinAt
    | coe z=>exact (spinTerminalInverse_finite_hol g z ((spinTerminalTarget_finite g z).mp hp)).contMDiffWithinAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminalSphereChart
