import TwoAxisHelicoid.PaperMaterialAxisOwnSignedEndInEveryFiber
import TwoAxisHelicoid.PaperTrueSingularFiberExcludesOppositeMaterialWindow
import TwoAxisHelicoid.PaperOneTrueAxisForAllRawSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped RealInnerProductSpace Topology Manifold ContDiff
/-- At every actual positive or negative pole singularity, every material
label has matching weak ideal sign. The same ideal division works for
every shrinking physical sequence, every ultrafilter and every height. -/
theorem true_axis_singular_fibers_respect_one_fixed_signed_ideal_division
    (s:PaperSurface){M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}
    (hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {m:E3}(axis:m=e1 ∨ m=e3):
    ∃g:RoundEndIdealCircle r→ℝ,∃u v:RoundEndIdealCircle r,Continuous g ∧ 0<g u ∧ g v<0 ∧
    ∀(a:ℕ→ℝ)(l:Ultrafilter ℕ),((l:Filter ℕ)≤atTop)→(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
      ∀t:ℝ,0<t→let X:=fun i q=>a i • coordinateToEuclidean (s.position q)
        let F:=materialLimitFiber l X (d ∘ j)
        let singular:=fun y:E3=>∀V∈𝓝 y,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,X i q∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q
        (u:ℂ)∈F (t • m) ∧ (v:ℂ)∈F ((-t) • m) ∧
          (singular (t • m)→∀w:RoundEndIdealCircle r,(w:ℂ)∈F (t • m)→0≤g w) ∧
          (singular ((-t) • m)→∀w:RoundEndIdealCircle r,(w:ℂ)∈F ((-t) • m) → g w≤0):=by
  let _:=S
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,gx,gz,cx,cz,zpos,zneg,xpos,xneg,_,_,sx,sz⟩:=
    two_actual_axes_determine_signed_opposite_open_ideal_arcs hm normal hS ax az d rp rr atlas core target rad cofinal
  have pull:∃(Γ:ℝ→M)(u v:RoundEndIdealCircle r)(Λ:Set M)(g:RoundEndIdealCircle r→ℝ),
      (∀t,(Γ t:E3)=t • m) ∧ Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧
      (∀p∈Λ,inner ℝ (p:E3) m=0) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
      ∀x y,0<g x → g y<0→RoundEndSpecifiedWindows d r Λ x y:=by
    rcases axis with rfl|rfl
    · refine ⟨X,xp,xn,(Subtype.val:M→E3) ⁻¹' x3Axis,gz,?_,lxp,lxn,?_,cz,xpos,xneg,sz⟩
      · intro t;rw [px];apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
      · rintro p ⟨t,eq⟩;rw [←eq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e1,dotProduct,Fin.sum_univ_three]
    · refine ⟨Z,zp,zn,(Subtype.val:M→E3) ⁻¹' x1Axis,gx,?_,lzp,lzn,?_,cx,zpos,zneg,sx⟩
      · intro t;rw [pz];apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
      · rintro p ⟨t,eq⟩;rw [←eq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e3,dotProduct,Fin.sum_univ_three]
  obtain ⟨Γ,u,v,Λ,g,coord,up,down,perp,ct,gu,gv,sep⟩:=pull
  refine ⟨g,u,v,ct,gu,gv,?_⟩
  intro a l finer pos sh t tp X F singular
  obtain ⟨here,there⟩:=true_signed_axis_supplies_material_labels_at_every_height s j jp d m Γ coord u v up down pos (sh.mono_left finer) t tp
  let H:={y:E3|inner ℝ y m=0}
  have closed:IsClosed H:=isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have under:∀p∈Λ,∀c:ℝ,0<c→c • (p:E3)∈H:=by intro p hp c _;change inner ℝ (c • (p:E3)) m=0;rw [real_inner_smul_left,perp _ hp,mul_zero]
  have mm:inner ℝ m m=1:=by
    rcases axis with rfl|rfl
    · rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e1,dotProduct,Fin.sum_univ_three]
    · rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial];simp [e3,dotProduct,Fin.sum_univ_three]
  have miss(q:ℝ)(qn:q≠0):q • m∉H:=by intro h;change inner ℝ (q • m) m=0 at h;rw [real_inner_smul_left,mm,mul_one] at h;exact qn h
  have nz(q:ℝ)(qn:q≠0):q • m≠0:=by intro e;apply miss q qn;rw [e];exact inner_zero_left _
  refine ⟨here,there,?_,?_⟩
  · intro sg w hw;by_contra! bad
    exact genuine_singular_fiber_cannot_contain_both_signed_material_labels s j jp d core target rad (sep u w gu bad)
      closed under finer pos sh (nz t tp.ne') (miss t tp.ne') sg here hw
  · intro sg w hw;by_contra! bad
    exact genuine_singular_fiber_cannot_contain_both_signed_material_labels s j jp d core target rad (sep w v bad gv)
      closed under finer pos sh (nz (-t) (neg_ne_zero.mpr tp.ne')) (miss (-t) (neg_ne_zero.mpr tp.ne')) sg hw there
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axis_singular_fibers_respect_one_fixed_signed_ideal_division
