import TwoAxisHelicoid.PaperSingularAxialFibersRespectPhysicalEndSigns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped RealInnerProductSpace Topology Manifold ContDiff

/-- On any common scale, a material mark shared by two singular poles
is an actual endpoint of the physical straight line perpendicular to
their axis. This also fixes the signs on both individual fibers. -/
theorem real_opposite_unit_pole_fibers_use_only_the_true_transverse_ends_for_their_common_marks
    (s:PaperSurface){M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}
    (hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {m:E3}(axis:m=e1 ∨ m=e3)
    {n:E3} (axes:(m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1))
    (T:ℝ→M)(ray:∀t,(T t:E3)=t • n)(u v:RoundEndIdealCircle r)
    (ru:Tendsto (d ∘ T) atTop (𝓝 (u:ℂ)))(rv:Tendsto (fun t=>d (T (-t))) atTop (𝓝 (v:ℂ))):
    ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ (∀w,g w=0 ↔ w=v ∨ w=u) ∧
    ∀(a:ℕ→ℝ)(l:Ultrafilter ℕ),((l:Filter ℕ)≤atTop) → (∀i,0<a i) → Tendsto a atTop (𝓝 0) →
      let X:=fun i q=>a i • coordinateToEuclidean (s.position q)
      let F:=materialLimitFiber l X (d ∘ j)
      let sing:=fun z:E3=>∀V∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,X i p∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p
      sing m → sing (-m) → ∀w:RoundEndIdealCircle r,((w:ℂ)∈F m → 0≤g w) ∧ ((w:ℂ)∈F (-m) → g w≤0):=by
  let _:=S
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,gx,gz,cx,cz,zpos,zneg,xpos,xneg,zgx,zgz,sx,sz⟩:=
    two_actual_axes_determine_signed_opposite_open_ideal_arcs hm normal hS ax az d rp rr atlas core target rad cofinal
  have pull:∃(Γ:ℝ→M)(i j:RoundEndIdealCircle r)(Λ:Set M)(g:RoundEndIdealCircle r→ℝ),
      (∀t,(Γ t:E3)=t • m) ∧ Tendsto (d ∘ Γ) atTop (𝓝 (i:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (j:ℂ)) ∧
      (∀p∈Λ,inner ℝ (p:E3) m=0) ∧ Continuous g ∧ 0<g i ∧ g j<0 ∧
      (∀w,g w=0 ↔ w=v ∨ w=u) ∧
      ∀x y,0<g x → g y<0→RoundEndSpecifiedWindows d r Λ x y:=by
    rcases axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have eq:T=Z:=by
        funext t;apply Subtype.ext;rw [ray,pz];apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
      subst T
      have eu:u=zp:=Subtype.ext (tendsto_nhds_unique ru lzp)
      have ev:v=zn:=Subtype.ext (tendsto_nhds_unique rv lzn)
      refine ⟨X,xp,xn,(Subtype.val:M→E3) ⁻¹' x3Axis,gz,?_,lxp,lxn,?_,cz,xpos,xneg,by simpa only [eu,ev] using zgz,sz⟩
      · intro t;rw [px];apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
      · rintro p ⟨t,eq⟩;rw [←eq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e1,dotProduct,Fin.sum_univ_three]
    · have eq:T=X:=by
        funext t;apply Subtype.ext;rw [ray,px];apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
      subst T
      have eu:u=xp:=Subtype.ext (tendsto_nhds_unique ru lxp)
      have ev:v=xn:=Subtype.ext (tendsto_nhds_unique rv lxn)
      refine ⟨Z,zp,zn,(Subtype.val:M→E3) ⁻¹' x1Axis,gx,?_,lzp,lzn,?_,cx,zpos,zneg,by simpa only [eu,ev] using zgx,sx⟩
      · intro t;rw [pz];apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
      · rintro p ⟨t,eq⟩;rw [←eq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e3,dotProduct,Fin.sum_univ_three]
  obtain ⟨Γ,i,jj,Λ,g,coord,up,down,perp,ct,gu,gv,zeroes,sep⟩:=pull
  refine ⟨g,ct,zeroes,?_⟩
  intro a l finer pos sh Y F sing plus minus w
  obtain ⟨here,there⟩:=true_signed_axis_supplies_material_labels_at_every_height s j jp d m Γ coord i jj up down pos (sh.mono_left finer) 1 zero_lt_one
  simp only [one_smul,neg_one_smul] at here there
  let H:={y:E3|inner ℝ y m=0}
  have closed:IsClosed H:=isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have under:∀p∈Λ,∀c:ℝ,0<c→c • (p:E3)∈H:=by intro p hp c _;change inner ℝ (c • (p:E3)) m=0;rw [real_inner_smul_left,perp _ hp,mul_zero]
  have mm:inner ℝ m m=1:=by
    rcases axis with rfl|rfl <;> rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> simp [e1,e3,dotProduct,Fin.sum_univ_three]
  have pm:m∉H:=by intro h;exact one_ne_zero (mm.symm.trans h)
  have nm:-m∉H:=by intro h;change inner ℝ (-m) m=0 at h;rw [inner_neg_left,mm] at h;norm_num at h
  have mn:m≠0:=by intro eq;apply pm;rw [eq];exact inner_zero_left _
  constructor
  · intro hw;by_contra! bad
    exact genuine_singular_fiber_cannot_contain_both_signed_material_labels s j jp d core target rad (sep i w gu bad)
      closed under finer pos sh mn pm plus here hw
  · intro hw;by_contra! bad
    exact genuine_singular_fiber_cannot_contain_both_signed_material_labels s j jp d core target rad (sep w jj bad gv)
      closed under finer pos sh (neg_ne_zero.mpr mn) nm minus hw there
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_opposite_unit_pole_fibers_use_only_the_true_transverse_ends_for_their_common_marks
