import TwoAxisHelicoid.PaperEveryGenuineFixedMaterialApproachIsFirstOrderRadialAtItsSpecifiedIdealMark
import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
/-- At each of the four genuine material ideal marks, the corresponding
original Euclidean straight ray is tangent to its exact outward material
radius, with error little-oh of actual collar depth. -/
theorem the_four_actual_axis_tails_are_little_o_from_their_own_original_straight_material_radii
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r) →
    (∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K) →
    ∃(X Z:ℝ→M)(xp xn zp zn:RoundEndIdealCircle r),
      (∀t,(X t:E3)=coordinateToEuclidean ![t,0,0]) ∧ (∀t,(Z t:E3)=coordinateToEuclidean ![0,0,t]) ∧
      Tendsto (d ∘ X) atTop (𝓝 (xp:ℂ)) ∧ Tendsto (fun t=>d (X (-t))) atTop (𝓝 (xn:ℂ)) ∧
      Tendsto (d ∘ Z) atTop (𝓝 (zp:ℂ)) ∧ Tendsto (fun t=>d (Z (-t))) atTop (𝓝 (zn:ℂ)) ∧
      xp≠xn ∧ zp≠zn ∧
      let error:=fun (Y:ℝ→M)(w:RoundEndIdealCircle r)(t:ℝ)=>dist (d (Y t)) (roundIdealRadialPoint w ‖d (Y t)‖)/(‖d (Y t)‖-r)
      Tendsto (error X xp) atTop (𝓝 0) ∧ Tendsto (error (fun t=>X (-t)) xn) atTop (𝓝 0) ∧
      Tendsto (error Z zp) atTop (𝓝 0) ∧ Tendsto (error (fun t=>Z (-t)) zn) atTop (𝓝 0):=by
  let _:=S
  intro d r R rp rr atlas core target atR escape
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,nx,nz,_⟩:=
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target atR escape
  obtain ⟨f,g,af,ag,fi,gi,xf,zg,_⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  obtain ⟨X',Z',cx,cz,px',pz',action,xHi,zHi,xLo,zLo,_⟩:=actual_two_axis_proper_parameter_rays ax az f g xf zg
  have ex:X'=X:=funext fun t=>Subtype.ext ((px' t).trans (px t).symm)
  have ez:Z'=Z:=funext fun t=>Subtype.ext ((pz' t).trans (pz t).symm)
  subst X';subst Z'
  have near:d.source∈cocompact M:=by simpa using core.compl_mem_cocompact
  obtain ⟨F,Finv,lf⟩:=round_end_reflection_ideal_homeomorph d f af fi rp rr atlas core target atR escape
  obtain ⟨G,Ginv,lg⟩:=round_end_reflection_ideal_homeomorph d g ag gi rp rr atlas core target atR escape
  have read (T:M≃ₜM)(H:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
      (ext:∀p:RoundEndIdealCircle r,Tendsto (d ∘ T ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (H p:ℂ)))
      (P Q:ℝ→M)(endP:Tendsto P atTop (cocompact M)) (a b:RoundEndIdealCircle r)
      (ea:Tendsto (d ∘ P) atTop (𝓝 (a:ℂ)))(eb:Tendsto (d ∘ Q) atTop (𝓝 (b:ℂ))) (tb:∀t,T (P t)=Q t):H a=b:=by
    have cv:=round_collar_action_carries_material_limit d T core target H ext P endP a ea
    exact Subtype.ext (tendsto_nhds_unique (cv.congr' (.of_forall fun t=>congrArg d (tb t))) eb)
  have fpx:=read f F lf X X xHi xp xp lxp lxp (fun t=>(action t).1)
  have fnx:=read f F lf (fun t=>X (-t)) (fun t=>X (-t)) xLo xn xn lxn lxn (fun t=>(action (-t)).1)
  have gpz:=read g G lg Z Z zHi zp zp lzp lzp (fun t=>(action t).2.2.1)
  have gnz:=read g G lg (fun t=>Z (-t)) (fun t=>Z (-t)) zLo zn zn lzn lzn (fun t=>(action (-t)).2.2.1)
  have ray(T:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts T)(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
      (tr:∀w:RoundEndIdealCircle r,Tendsto (d ∘ T ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 (B w:ℂ)))
      (P:ℝ→M)(endP:Tendsto P atTop (cocompact M))(a:RoundEndIdealCircle r)(ba:B a=a)
      (ea:Tendsto (d ∘ P) atTop (𝓝 (a:ℂ)))(fix:∀x,T (P x)=P x):
      Tendsto (fun t:ℝ=>dist (d (P t)) (roundIdealRadialPoint a ‖d (P t)‖)/(‖d (P t)‖-r)) atTop (𝓝 0):=by
    have src:∀ᶠ x:ℝ in atTop,P x∈d.source:=endP near
    have more:∀ᶠ x:ℝ in atTop,r<‖d (P x)‖:=by
      filter_upwards [src] with x hx
      have both:=d.map_source hx;rw [target] at both;exact both.1
    apply every_genuine_fixed_approach_is_little_o_from_its_own_exact_material_radius d T anti rp rr atlas core target atR escape a (by simpa only [ba] using tr a) ea more
    filter_upwards [src] with x hx
    change d (T (d.symm (d (P x))))=d (P x)
    rw [d.left_inv hx,fix]
  exact ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,nx,nz,
    ray f af F lf X xHi xp fpx lxp (fun t=>(action t).1),
    ray f af F lf (fun t=>X (-t)) xLo xn fnx lxn (fun t=>(action (-t)).1),
    ray g ag G lg Z zHi zp gpz lzp (fun t=>(action t).2.2.1),
    ray g ag G lg (fun t=>Z (-t)) zLo zn gnz lzn (fun t=>(action (-t)).2.2.1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_four_actual_axis_tails_are_little_o_from_their_own_original_straight_material_radii
