import TwoAxisHelicoid.PaperFirstMergerRegularNeckBelongsToCoreImmediatelyAboveThreshold
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import TwoAxisHelicoid.PaperEveryHarmonicImmersionHasPositiveTransverseRadiusHessian
import TwoAxisHelicoid.PaperSameLevelLocalMinimaCannotAccumulateAtANonminimum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold

/-- At a single regular support point an accumulating sequence of same-sphere
relative local minima forces that point itself to be a support local minimum. -/
theorem FirstMergerRawBlowdown.single_regular_point_separates_same_radius_support_minima
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {x:E3}(reg:x∈D.L\D.P){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (single:¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L x):
    let ρ:=fun y:E3=>‖y‖^2
    ¬IsLocalMinOn ρ D.L x→∀ᶠ y in 𝓝 x,y∈D.L→ρ y=ρ x→¬IsLocalMinOn ρ D.L y:=by
  intro ρ no
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let Q:=D.atlas.patches x reg
  let F:=coordinateToEuclidean ∘ Q.position
  let f:=ρ ∘ F
  have center:F 0=x:=Q.center
  have z0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have lift {U:Set ℂ}(u:U∈𝓝 (0:ℂ)):∀ᶠ y in 𝓝 x,y∈D.L→y∈F '' U:=
    single_sheet_actual_patch_fills_nearby_support D.finer D.atlas reg (D.regular x reg.2) D.hits _ nc un orth single Q u
  have no0:¬IsLocalMin f 0:=by
    intro m
    apply no
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [lift (U:={w|f 0≤f w}) m] with y sur yl
    obtain ⟨z,le,rfl⟩:=sur yl
    change f 0 ≤ f z at le
    simpa only [f,comp_apply,center] using le
  have harmonic(j:Fin 3):HarmonicAt (fun z=>Q.position z j) 0:=(Q.harmonic 0 z0).comp_CLM (ContinuousLinearMap.proj j)
  obtain ⟨an,pos⟩:=positive_transverse_squared_radius_in_genuine_harmonic_chart harmonic (Q.regular 0 z0)
  have isolated:=analytic_planar_nonminimum_excludes_nearby_same_level_local_minima (f:=f) an no0 pos
  let U:Set ℂ:=ball 0 (1/4096:ℝ)∩{w|f w=f 0→IsLocalMin f w→w=0}
  have near:U∈𝓝 (0:ℂ):=inter_mem (isOpen_ball.mem_nhds z0) isolated
  filter_upwards [lift near] with y cover yl eq miny
  obtain ⟨z,⟨zin,iso⟩,rfl⟩:=cover yl
  have eq0:f z=f 0:=by simpa only [f,comp_apply,center] using eq
  have ct:ContinuousAt F z:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic z zin).continuousAt
  have target:Tendsto F (𝓝 z) (𝓝[D.L] (F z)):=tendsto_nhdsWithin_iff.mpr
    ⟨ct.tendsto,Filter.mem_of_superset (isOpen_ball.mem_nhds zin) (fun w hw=>Q.in_limit w hw)⟩
  have m:IsLocalMin f z:=target.eventually miny
  have e:z=0:=iso eq0 m
  exact no0 (e ▸ m)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.single_regular_point_separates_same_radius_support_minima
