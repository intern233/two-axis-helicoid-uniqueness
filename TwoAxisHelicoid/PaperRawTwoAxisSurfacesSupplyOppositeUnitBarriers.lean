import TwoAxisHelicoid.PaperWholeCompactWrongSideWindowsExcludedAboveBarriers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- The curvature-unbounded scales of the actual two-axis surface realize
both signed unit barriers simultaneously. No offset plane is an input. -/
theorem no_fill_has_true_rescalings_with_opposite_signed_unit_height_barriers
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    ‖m‖=1 ∧ ∃(a:ℕ→ℝ)(l:Ultrafilter ℕ),(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧ ((l:Filter ℕ)≤atTop) ∧
    ∀(K:Set E3)(U:Set (RoundEndIdealCircle r)),IsCompact K → IsCompact U →
      (((∀x∈K,1≤ inner ℝ x m) ∧ ∀w∈U,g w<0) ∨ ((∀x∈K,inner ℝ x m≤ -1) ∧ ∀w∈U,0<g w)) →
      ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀x∈K,∀w∈U,∀q:s.carrier,dist (a i • coordinateToEuclidean (s.position q)) x<δ →
        δ≤dist (d (j q)) (w:ℂ):=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_opposite_signed_compact_material_windows_are_excluded_beyond_true_planes
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  obtain ⟨a,P,L,l,ap,sh,_,_,org,_,fine,blow,reg,hits,outside,⟨A⟩,z,sz,unit⟩:=raw_two_axis_has_unit_singular_blowdown s horizontal vertical
  obtain ⟨flat,conf,exclude⟩:=all a sh fine A org blow reg hits outside
  have zz:‖inner ℝ z m • m‖=1:=by rw [←(conf z sz).1,unit]
  rw [norm_smul,flat.1,mul_one,Real.norm_eq_abs] at zz
  have signs:inner ℝ z m=1 ∨ inner ℝ z m= -1:=by
    rcases le_or_gt 0 (inner ℝ z m) with pos|neg
    · exact Or.inl ((abs_of_nonneg pos).symm.trans zz)
    · exact Or.inr (by rw [abs_of_neg neg] at zz;linarith)
  have symmetric(b:ℝ)(f:IsFlatBlowdownPlane A m b):IsFlatBlowdownPlane A m (-b):=by
    rcases axis with rfl|rfl
    · exact flat_plane_e1_neg s horizontal vertical A blow reg hits outside f
    · exact flat_plane_e3_neg s horizontal vertical A blow reg hits outside f
  have barriers:IsFlatBlowdownPlane A m 1 ∧ IsFlatBlowdownPlane A m (-1):=by
    have h:=(conf z sz).2;rcases signs with p|n
    · rw [p] at h;exact ⟨h,symmetric 1 h⟩
    · rw [n] at h;exact ⟨by simpa only [neg_neg] using symmetric (-1) h,h⟩
  refine ⟨m,g,u,v,axis,ct,gu,gv,flat.1,a,l,ap,sh,fine,?_⟩
  intro K U ck cu conditions
  rcases conditions with ⟨kh,ul⟩|⟨kl,uh⟩
  · exact exclude 1 barriers.1 K U ck cu (Or.inl ⟨zero_lt_one,kh,ul⟩)
  · exact exclude (-1) barriers.2 K U ck cu (Or.inr ⟨by norm_num,kl,uh⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_has_true_rescalings_with_opposite_signed_unit_height_barriers
