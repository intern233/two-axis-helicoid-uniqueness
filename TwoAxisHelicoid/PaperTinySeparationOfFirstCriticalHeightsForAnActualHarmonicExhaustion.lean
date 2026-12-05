import TwoAxisHelicoid.PaperSplitOnlyIsolatedNonminimumCriticalValuesByTinyConstantShifts
import TwoAxisHelicoid.PaperRealCompactAnnularBandsHaveFinitelyManyRadialCriticalValues
import TwoAxisHelicoid.PaperBothSpecifiedOriginalLowerComponentsMeetAtOneIsolatedCriticalHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)

/-- The squared radius of a harmonic immersion is smooth in its true induced atlas. -/
theorem material_harmonic_squared_radius_is_smooth {S:Type}[TopologicalSpace S][ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S](X:S→Fin 3→ℝ)(charts:∀e∈atlas ℂ S,HarmonicImmersionChart X e):
    ContMDiff Rplane 𝓘(ℝ) ∞ (fun q=>‖coordinateToEuclidean (X q)‖^2):=by
  intro q
  let f:=fun w=>‖coordinateToEuclidean (X w)‖^2
  let e:=chartAt ℂ q
  have qs:q∈e.source:=mem_chart_source ℂ q
  obtain ⟨har,_,inj⟩:=charts e (chart_mem_atlas ℂ q) (e q) (e.map_source qs)
  obtain ⟨an,_⟩:=positive_transverse_squared_radius_in_genuine_harmonic_chart har inj
  have sm:ContMDiffAt Rplane 𝓘(ℝ) ∞ (f ∘ e.symm) (e q):=an.contDiffAt.contMDiffAt
  have eq:f=ᶠ[𝓝 q] (f ∘ e.symm) ∘ e:=by
    filter_upwards [e.open_source.mem_nhds qs] with w ws
    exact (congrArg f (e.left_inv ws)).symm
  exact (sm.comp q (smoothSurfaceChart_at q qs)).congr_of_eventuallyEq eq

/-- At a given first reconnection height of the physical squared radius,
a true nonminimum critical point, with its original local radial geometry,
is reached by both designated endpoints through distinct components of one
open domain sandwiched between two arbitrarily close physical sublevels. -/
theorem harmonic_first_reconnection_has_two_specified_arms_at_a_genuine_critical_germ
    {S:Type}[TopologicalSpace S][T4Space S][ChartedSpace ℂ S][IsManifold 𝓘(ℂ) ω S]
    [LocallyPathConnectedSpace S][PathConnectedSpace S](X:S→Fin 3→ℝ)(charts:∀e∈atlas ℂ S,HarmonicImmersionChart X e)
    (p q:S){h ε:ℝ}(ep:0<ε):
    let f:=fun w=>‖coordinateToEuclidean (X w)‖^2
    (∀b:ℝ,IsCompact {w|f w≤b})→f p<h-3*ε→f q<h-3*ε→q∉connectedComponentIn {w|f w<h} p→
    (∀b:ℝ,h<b→q∈connectedComponentIn {w|f w<b} p)→
    ∃(g:S→ℝ)(c:ℝ)(o:S)(k:ℝ),Continuous g ∧ (∀w,|g w-f w|<ε) ∧ h-2*ε≤c ∧ c<h+2*ε ∧
      g o=c ∧ g=ᶠ[𝓝 o] (fun w=>f w+k) ∧ ¬IsLocalMin f o ∧ ¬spinSurfaceRegularAt f o ∧
      q∉connectedComponentIn {w|g w<c} p ∧ o∈closure (connectedComponentIn {w|g w<c} p) ∧
      o∈closure (connectedComponentIn {w|g w<c} q) ∧ o∈closure ({w|g w≤c}\closure (connectedComponentIn {w|g w<c} p)):=by
  intro f compact pa qa sep upper
  let K:Set S:={w|f w≤h+3*ε}
  have ck:IsCompact K:=compact _
  have sf:=material_harmonic_squared_radius_is_smooth X charts
  obtain ⟨_,fin,iso⟩:=compact_harmonic_bands_have_finite_radial_critical_values_and_nonminimum_points X charts ck
  have toC:{w|w∈K ∧ ¬spinSurfaceRegularAt f w ∧ ¬IsLocalMin f w}⊆(K∩{w|¬spinSurfaceRegularAt f w})∩{w|¬IsLocalMin f w}:=
    fun _ z=>⟨⟨z.1,z.2.1⟩,z.2.2⟩
  obtain ⟨g,sg,close,distinct,model⟩:=split_isolated_nonminimum_critical_values_with_original_germs ck f sf ε ep
    (fin.subset toC) (fun p pk cr nm=>iso p ⟨⟨pk,cr⟩,nm⟩)
  have small(w:S):g w-f w<ε:= (abs_lt.mp (close w)).2
  have large(w:S):-ε<g w-f w:=(abs_lt.mp (close w)).1
  have csub(r:ℝ):IsCompact {w|g w≤r}:=(compact (r+ε)).of_isClosed_subset
    (isClosed_le sg.continuous continuous_const) (fun w hw=>by change g w≤r at hw;change f w≤r+ε;linarith only [large w,hw])
  have first:q∉connectedComponentIn {w|g w<h-2*ε} p:=fun hh=>sep (connectedComponentIn_mono p
    (show {w|g w<h-2*ε}⊆{w|f w<h} by intro w h;change g w<_ at h;change f w<_;linarith only [large w,h,ep]) hh)
  have last:q∈connectedComponentIn {w|g w<h+2*ε} p:=connectedComponentIn_mono p
    (show {w|f w<h+ε}⊆{w|g w<h+2*ε} by intro w h;change f w<_ at h;change g w<_;linarith only [small w,h])
    (upper (h+ε) (lt_add_of_pos_right _ ep))
  have within(w:S)(hgw:g w≤h+2*ε):w∈K:=by change f w≤h+3*ε;linarith only [large w,hgw]
  obtain ⟨c,bd,bc,cut,_,o,val,⟨crit,no⟩,left,right,out⟩:=separated_material_endpoints_at_one_simple_height_share_a_true_attachment
    g sg csub p q (A:=h-2*ε) (B:=h+2*ε) (by linarith only [pa,small p]) (by linarith only [qa,small q]) first last
    (by intro w hw v hv he;exact distinct ⟨within w hw.1.2,hw.2⟩ ⟨within v hv.1.2,hv.2⟩ he)
  obtain ⟨reg,nm,k,germ⟩:=model o (within o (val.trans_le bc.le)) crit no
  exact ⟨g,c,o,k,sg.continuous,close,bd,bc,val,germ,nm,reg,fun hit=>lt_irrefl c ((cut c).mp hit),left,right,out⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_harmonic_squared_radius_is_smooth
#print axioms TwoAxisHelicoid.Paper.harmonic_first_reconnection_has_two_specified_arms_at_a_genuine_critical_germ
