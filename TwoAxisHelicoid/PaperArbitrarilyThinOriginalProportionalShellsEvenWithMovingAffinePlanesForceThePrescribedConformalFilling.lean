import TwoAxisHelicoid.PaperShrinkingWidthInMovingOriginalAffineSlabsForcesZeroOffsetsAndACentralPlanarShellInEachGenuineBlowdown
import TwoAxisHelicoid.PaperOneLocallyPlanarPhysicalShellOfASingleUnmarkedBlowdownForcesTheOriginalPrescribedConformalFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- On even one sequence of proportional spatial shells, vanishing
normalized width in moving affine directions suffices for the prescribed
analytic filling. The original planes may translate and rotate independently. -/
theorem paper_construction_2_9_part_2_from_arbitrarily_thin_proportional_original_shells_about_moving_affine_planes
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (thin:∀ε>0,∀η>0,∃a:ℝ,0<a ∧ a<η ∧ ∃v:E3,‖v‖=1 ∧ ∃c:ℝ,∀p:s.carrier,
      let y:=a • coordinateToEuclidean (s.position p)
      1/3<‖y‖→‖y‖<3→|inner ℝ y v-c|≤ε):
    letI:=T
    ∃W:ChartedSpace ℂ (OnePoint M),letI:=W
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=T
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i):0<e i:=by dsimp [e];positivity
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ap small v vu c slab using fun i:ℕ=>thin (e i) (ep i) (e i) (ep i)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) ez
  obtain ⟨f,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have sh':Tendsto (a ∘ f) atTop (𝓝 0):=sh.comp inc.tendsto_atTop
  obtain ⟨n,unit,_,_,plane⟩:=shrinking_original_affine_slabs_force_a_central_planar_shell_and_zero_offsets_in_the_same_blowdown
    s finer sh' A blow reg hits outside (v:=v ∘ f) (e:=e ∘ f) (c:=c ∘ f)
    (.of_forall fun i=>vu (f i)) ((ez.comp inc.tendsto_atTop).mono_left finer) (.of_forall fun i=>slab (f i))
  exact paper_construction_2_9_part_2_of_one_central_planar_shell_of_a_single_genuine_unmarked_blowdown
    s finer sh' A blow reg hits outside hs normal hT unit plane
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_from_arbitrarily_thin_proportional_original_shells_about_moving_affine_planes
