import TwoAxisHelicoid.PaperBoundaryReflectionGivesSignedOpenArcs
import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Manifold ContDiff Topology
/-- Either single genuine axis already cuts a deep terminal collar between
two full open angular windows. This applies independently to both axes of
the original surface in the very same prescribed conformal chart. -/
theorem two_actual_axes_determine_signed_opposite_open_ideal_arcs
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
      ∃gx gz:RoundEndIdealCircle r→ℝ,Continuous gx ∧ Continuous gz ∧
        0<gx zp ∧ gx zn<0 ∧ 0<gz xp ∧ gz xn<0 ∧
        (∀w,gx w=0 ↔ w=xn ∨ w=xp) ∧ (∀w,gz w=0 ↔ w=zn ∨ w=zp) ∧
        (∀u v,0<gx u→gx v<0→RoundEndSpecifiedWindows d r ((Subtype.val:M→E3) ⁻¹' x1Axis) u v) ∧
        (∀u v,0<gz u→gz v<0→RoundEndSpecifiedWindows d r ((Subtype.val:M→E3) ⁻¹' x3Axis) u v):=by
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
  have sep (Γ:ℝ→M)(cg:Continuous Γ)(endsPos:Tendsto Γ atTop (cocompact M))
      (endsNeg:Tendsto (fun t=>Γ (-t)) atTop (cocompact M)) (u v:RoundEndIdealCircle r)
      (diff:u≠v)(lp:Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (u:ℂ))) (hp:Tendsto (d ∘ Γ) atTop (𝓝 (v:ℂ)))
      (B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Function.Involutive B)(bu:B u=u)(bv:B v=v)
      (a b:RoundEndIdealCircle r)(ab:a≠b)(ba:B a=b):
      ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ 0<g a ∧ g b<0 ∧ (∀w,g w=0 ↔ w=u ∨ w=v) ∧
      ∀x y,0<g x→g y<0→RoundEndSpecifiedWindows d r (range Γ) x y:=by
    have lo:Tendsto Γ atBot (cocompact M):=by simpa [Function.comp_def] using endsNeg.comp tendsto_neg_atBot_atTop
    have low:Tendsto (d ∘ Γ) atBot (𝓝 (u:ℂ)):=by simpa [Function.comp_def] using lp.comp tendsto_neg_atBot_atTop
    exact material_line_with_swapped_transverse_ends_has_two_signed_open_arcs d rp target Γ cg (lo near) (endsPos near) u v diff low hp B inv bu bv a b ab ba
  have xSet:range X=(Subtype.val:M→E3) ⁻¹' x1Axis:=by
    ext y
    constructor
    · rintro ⟨t,rfl⟩;exact ⟨t,(px t).symm⟩
    · rintro ⟨t,eq⟩;exact ⟨t,Subtype.ext ((px t).trans eq)⟩
  have zSet:range Z=(Subtype.val:M→E3) ⁻¹' x3Axis:=by
    ext y
    constructor
    · rintro ⟨t,rfl⟩;exact ⟨t,(pz t).symm⟩
    · rintro ⟨t,eq⟩;exact ⟨t,Subtype.ext ((pz t).trans eq)⟩
  obtain ⟨rx,cx',px',nx',ex,sepX⟩:=sep X cx xHi xLo xn xp nx.symm lxn lxp F Finv fnx fpx zp zn nz fz
  obtain ⟨rz,cz',pz',nz',ez,sepZ⟩:=sep Z cz zHi zLo zn zp nz.symm lzn lzp G Ginv gnz gpz xp xn nx gx
  exact ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,rx,rz,cx',cz',px',nx',pz',nz',ex,ez,xSet ▸ sepX,zSet ▸ sepZ⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_actual_axes_determine_signed_opposite_open_ideal_arcs
