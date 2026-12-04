import TwoAxisHelicoid.PaperMarkedConicalNormalLimit
import TwoAxisHelicoid.PaperShrinkingContactNormalMarks
import TwoAxisHelicoid.PaperSecondarySingularCapPreservesTests
import TwoAxisHelicoid.PaperOriginalAxesPlaneChoice

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- A secondary blowdown of any isolated two-axis atlas has a positive
unit mark. If regular in the new atlas, its full tangent plane is
perpendicular to the specified conical height gradient. -/
theorem raw_isolated_axes_secondary_singular_blowdown_with_conical_tangent
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    : ∃(m:E3)(κ:ℝ)(ρ:ℕ→ℝ),(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0 ∧ 0<κ ∧ κ<1 ∧
      (∀i,0<ρ i) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∃(j φ:ℕ→ℕ)(u:Ultrafilter ℕ)(S₁ L₁:Set E3),
      let b(k:ℕ):=a (j (φ k))/ρ (φ k)
      ∃B:BlowdownRegularAtlas s b u S₁ L₁,Tendsto j atTop atTop ∧ StrictMono φ ∧ (∃z∈S₁,z≠0) ∧
        Tendsto b atTop (𝓝 0) ∧ (u:Filter ℕ)≤atTop ∧ 0∈S₁ ∧ IsClosed L₁ ∧ IsFlatBlowdownPlane B m 0 ∧ (∃v∈L₁,‖v‖=1 ∧ κ ≤ inner ℝ v m ∧
          (v∉S₁ → ∀u∈B.tangentPlane v,inner ℝ (coordinateToEuclidean u) (m-κ • v)=0)) ∧
        (∃μ:ℝ,0<μ ∧ ∀z∈S₁,μ*‖z‖ ≤ |inner ℝ z m|) ∧
        (∀x∈S₁,∀V∈𝓝 x,∀K:ℝ,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q=>b k • s.position q) p) ∧
        (∀x∉S₁,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q=>b k • s.position q) p≤H) ∧
        (∀x∈L₁,∀V∈𝓝 x,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V) ∧
        (∀x∉L₁,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∉V):=by
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have normal:=raw_isolated_axes_normal_plane_choice s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth
  obtain ⟨m,axis,flat⟩:∃m:E3,(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0:=
    normal.elim (fun h=>⟨e1,Or.inl rfl,h⟩) (fun h=>⟨e3,Or.inr rfl,h⟩)
  obtain ⟨κ,ρ,y,v,kp,k1,rp,rs,tag,vn,cv,upper,event,no⟩:=raw_shrinking_polar_marks_with_actual_normal_residual
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨j,ψ,u,S₁,L₁,B,jl,mono,chosen,sing,sh,fu,zs,cl,plane,vL,gap,bl,bd,ht,off⟩:=
    raw_secondary_singular_cap_preserving_extra_tests s horizontal vertical finer shrinks A iso blowup regular hits outside
      N nc unit orth m axis flat ρ rp y (fun i=>(tag i).2) cv (kp.trans_le upper) no _ event
  refine ⟨m,κ,ρ,axis,flat,kp,k1,rp,rs,j,ψ,u,S₁,L₁,B,jl,mono,sing,sh,fu,zs,cl,plane,⟨v,vL,vn,upper,?_⟩,gap,bl,bd,ht,off⟩
  intro vr
  choose p loc rem using chosen
  let X(i:ℕ):=(a (j i)/ρ i) • coordinateToEuclidean (s.position (p i))
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have near(i:ℕ):dist (X i) (y i)<e i:=by
    have eq:ρ i • X i=a (j i) • coordinateToEuclidean (s.position (p i)):=by
      rw [show X i= (a (j i)/ρ i) • coordinateToEuclidean (s.position (p i)) from rfl,smul_smul]
      rw [show ρ i*(a (j i)/ρ i)=a (j i) by field_simp [(rp _).ne']]
    have d:=loc i
    rw [←eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos (rp i)] at d
    apply lt_of_mul_lt_mul_left _ (rp i).le
    exact d.trans_eq (by dsimp [e];ring)
  have close:Tendsto (fun i=>dist (X i) (y i)) atTop (𝓝 0):=squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have xv:Tendsto X atTop (𝓝 v):=cv.congr_dist (by simpa only [dist_comm] using close)
  let w(i:ℕ):=m-κ • y i
  have residue:Tendsto (fun i=>‖w i-unorientedNormalProj (N (p i)) (w i)‖) atTop (𝓝 0):=
    squeeze_zero (fun _=>norm_nonneg _) (fun i=>(rem i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have normals:Tendsto w atTop (𝓝 (m-κ • v)):=tendsto_const_nhds.sub (tendsto_const_nhds.smul cv)
  exact B.marked_normal_residual_limit fu ⟨vL,vr⟩ bd ht off N unit orth (p ∘ ψ)
    ((xv.comp mono.tendsto_atTop).mono_left fu) ((normals.comp mono.tendsto_atTop).mono_left fu)
    ((residue.comp mono.tendsto_atTop).mono_left fu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axes_secondary_singular_blowdown_with_conical_tangent
