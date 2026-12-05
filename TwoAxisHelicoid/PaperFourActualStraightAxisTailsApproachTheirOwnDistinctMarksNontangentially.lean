import TwoAxisHelicoid.PaperReflectionFixedOriginalPointsEnterNontangentialCones
import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
/-- The four prescribed physical rays themselves enter Stolz cones at
their individual material marks. One constant works for all four rays. -/
theorem four_actual_axis_rays_reach_their_specified_ideal_angles_in_stolz_cones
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
      ∃C>0,∀ᶠ t:ℝ in atTop,
        dist (d (X t)) (xp:ℂ)≤C*(‖d (X t)‖-r) ∧ dist (d (X (-t))) (xn:ℂ)≤C*(‖d (X (-t))‖-r) ∧
        dist (d (Z t)) (zp:ℂ)≤C*(‖d (Z t)‖-r) ∧ dist (d (Z (-t))) (zn:ℂ)≤C*(‖d (Z (-t))‖-r):=by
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
  have fz:=read f F lf Z (fun t=>Z (-t)) zHi zp zn lzp lzn (fun t=>(action t).2.2.2)
  have gpz:=read g G lg Z Z zHi zp zp lzp lzp (fun t=>(action t).2.2.1)
  have gnz:=read g G lg (fun t=>Z (-t)) (fun t=>Z (-t)) zLo zn zn lzn lzn (fun t=>(action (-t)).2.2.1)
  have gx:=read g G lg X (fun t=>X (-t)) xHi xp xn lxp lxn (fun t=>(action t).2.1)
  have nf:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id:=by
    intro eq;have a:=congrFun eq zp;change F zp=zp at a;exact nz (a.symm.trans fz)
  have ng:(G:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id:=by
    intro eq;have a:=congrFun eq xp;change G xp=xp at a;exact nx (a.symm.trans gx)
  have cone(T:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts T)(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
      (bi:Involutive B)(bn:(B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
      (tr:∀w:RoundEndIdealCircle r,Tendsto (d ∘ T ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 (B w:ℂ)))
      (P:ℝ→M)(endP:Tendsto P atTop (cocompact M))(a b:RoundEndIdealCircle r)(ab:a≠b)(ba:B a=a)(bb:B b=b)
      (ea:Tendsto (d ∘ P) atTop (𝓝 (a:ℂ)))(fix:∀x,T (P x)=P x):
      ∃C>0,∀ᶠ t:ℝ in atTop, r<‖d (P t)‖ ∧ dist (d (P t)) (a:ℂ)≤C*(‖d (P t)‖-r):=by
    obtain ⟨C,pos,con⟩:=original_fixed_material_points_approach_each_reflection_end_nontangentially d T anti rp rr atlas core target atR escape B bi bn tr a b ab ba bb
    have src:∀ᶠ x:ℝ in atTop,P x∈d.source:=endP near
    have more:∀ᶠ x:ℝ in atTop,r<‖d (P x)‖:=by
      filter_upwards [src] with x hx
      have both:=d.map_source hx;rw [target] at both;exact both.1
    have into:Tendsto (d ∘ P) atTop (𝓝[{z:ℂ|r<‖z‖}] (a:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨ea,more⟩
    refine ⟨C,pos,?_⟩
    filter_upwards [src,more,into.eventually con] with t hx lo cond
    exact ⟨lo,cond (by change d (T (d.symm (d (P t))))=d (P t);rw [d.left_inv hx,fix])⟩
  obtain ⟨A,a,ea⟩:=cone f af F Finv nf lf X xHi xp xn nx fpx fnx lxp (fun t=>(action t).1)
  obtain ⟨B,b,eb⟩:=cone f af F Finv nf lf (fun t=>X (-t)) xLo xn xp nx.symm fnx fpx lxn (fun t=>(action (-t)).1)
  obtain ⟨C,c,ec⟩:=cone g ag G Ginv ng lg Z zHi zp zn nz gpz gnz lzp (fun t=>(action t).2.2.1)
  obtain ⟨D,e,ed⟩:=cone g ag G Ginv ng lg (fun t=>Z (-t)) zLo zn zp nz.symm gnz gpz lzn (fun t=>(action (-t)).2.2.1)
  refine ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,nx,nz,A+B+C+D,by positivity,?_⟩
  filter_upwards [ea,eb,ec,ed] with t ha hb hc hd
  exact ⟨ha.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ha.1.le)),
    hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hb.1.le)),
    hc.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hc.1.le)),
    hd.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hd.1.le))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.four_actual_axis_rays_reach_their_specified_ideal_angles_in_stolz_cones
