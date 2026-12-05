import TwoAxisHelicoid.PaperAConcentratedTruePoleDeterminesTheCommonEquatorOnEveryOriginalScale
import TwoAxisHelicoid.PaperBothTransverseRayEndsMustMarkBothAxialPolesOnTheIdenticalBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single blowdown of a nonfillable original two-axis end has two
opposite nonzero curvature singularities. Both actual endpoints of the
perpendicular straight line belong to each singular fiber on this very
same blowdown. The central plane is the one determined on all original scales. -/
theorem no_fill_yields_one_raw_blowdown_sharing_both_true_transverse_marks_at_its_two_singular_poles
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
    ∃(m n:E3)(Γ:ℝ→M)(u v:RoundEndIdealCircle r),
      ((m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1)) ∧ (∀t,(Γ t:E3)=t • n) ∧
      Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧ u≠v ∧
      ∃(a:ℕ→ℝ)(S L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s a l S L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧
    (∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧ IsFlatBlowdownPlane A m 0 ∧ m∈S ∧ -m∈S ∧
      let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
      (u:ℂ)∈F m ∧ (u:ℂ)∈F (-m) ∧ (v:ℂ)∈F m ∧ (v:ℂ)∈F (-m):=by
  obtain ⟨m,g,_,_,axis,_,_,_,flat,each⟩:=no_fill_all_marked_poles_and_every_regular_equator_use_one_true_frame
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  obtain ⟨n,Γ,u,v,axes,line,lp,ln,distinct,rect⟩:=true_transverse_axis_end_marks_on_two_poles_form_a_full_rectangle
    s hs normal hS horizontal vertical j jp d rp rr atlas core target rad cofinal m axis
  refine ⟨m,n,Γ,u,v,axes,line,lp,ln,distinct,?_⟩
  obtain ⟨x,pole,h⟩:∃x:E3,(x=m ∨ x= -m) ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) x u:=by
    rcases each u with pos|neg
    · exact ⟨m,Or.inl rfl,pos.2⟩
    · exact ⟨-m,Or.inr rfl,neg.2⟩
  obtain ⟨a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,xs,mark⟩:=
    original_joint_curvature_concentration_gives_a_single_raw_singularity_with_the_prescribed_mark s (d ∘ j) x u h
  obtain ⟨_,_,_,_,_,_,_,sy⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blow reg hits outside
  have flip:halfTurnY_E3 m= -m:=by
    rcases axis with rfl|rfl <;> apply PiLp.ext <;> intro k <;> fin_cases k <;> norm_num [e1,e3,halfTurnY_E3,halfTurnY,coordinateToEuclidean]
  have sym:(-m)∈P ↔ m∈P:=by simpa only [flip] using sy m
  have both:m∈P ∧ -m∈P:=by
    rcases pole with rfl|rfl
    · exact ⟨xs,sym.mpr xs⟩
    · exact ⟨sym.mp xs,xs⟩
  refine ⟨a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,flat a sh finer A org blow reg hits outside,both.1,both.2,?_⟩
  apply rect a A.positive l (sh.mono_left finer)
  rcases pole with rfl|rfl
  · exact Or.inl mark
  · exact Or.inr mark
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_yields_one_raw_blowdown_sharing_both_true_transverse_marks_at_its_two_singular_poles
