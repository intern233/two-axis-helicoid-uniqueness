import TwoAxisHelicoid.PaperTheSignedTurningOfAHolomorphicHeightDivergesAroundEveryCofinalRegularValueOfTheOpenAnnulus
import TwoAxisHelicoid.PaperAtEachPrescribedPhysicalHeightPlaneResidualExactConjugatesOccurEverywhereOnTheIdealCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- At every specified physical height, a residual set of genuine conjugate
levels has signed turning tending to minus infinity on all sufficiently
deep collar circles on which that physical height-conjugate pair is
avoided. Its exceptional circle radii form a countable set. -/
theorem each_fixed_original_physical_height_plane_has_residual_conormal_centers_with_unbounded_negative_angular_turning
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (t:ℝ)(rt:r<t)(tr:t≤R)(U:E3≃ₗᵢ[ℝ]E3)(v:E3)(H:ℂ→ℂ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (realHeight:∀z:ℂ,r<‖z‖→‖z‖<t→(H z).re=(U (d.symm z:E3)-v) 2):
    ∀c:ℝ,∃G:Set ℝ,IsGδ G ∧ Dense G ∧ ∀y∈G,
      let w:ℂ:=(c:ℂ)+I*(y:ℂ)
      ∃E:Set ℝ,E.Countable ∧ (∀ρ∈Ioo r t,ρ∈E ↔ ∃z:ℂ,‖z‖=ρ ∧ H z=w) ∧
        ∀B:ℝ,∀ᶠ ρ:ℝ in 𝓝[>] r,ρ∉E→
          (circleIntegral (logDeriv (fun z=>H z-w)) 0 ρ/(2*Real.pi*I)).re<B:=by
  intro c
  obtain ⟨G,gg,gd,all⟩:=each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
    s hs j jp normal hS d rp rR ad target cofinal t rt tr U v H hol realHeight c
  let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have ru:‖(r:ℂ)‖=r:=by simp [Real.norm_eq_abs,abs_of_pos rp]
  have vals (y:ℝ)(yg:y∈G)(b:ℝ)(br:r<b)(bt:b≤t):
      {z:ℂ|r<‖z‖ ∧ ‖z‖<b ∧ H z=(c:ℂ)+I*(y:ℂ)}.Infinite:=by
    apply (all y yg (r:ℂ) ru univ univ_mem b br 0).mono
    rintro z ⟨_,zr,cut,_,_,_,_,val⟩
    exact ⟨zr,cut.trans_le (min_le_right _ _),val⟩
  have non:∃p∈Ω,∃q∈Ω,H p≠H q:=by
    obtain ⟨lo,gl,neg⟩:=gd.exists_mem_open isOpen_Iio (show (Iio (0:ℝ)).Nonempty from ⟨-1,by norm_num⟩)
    obtain ⟨hi,gh,pos⟩:=gd.exists_mem_open isOpen_Ioi (show (Ioi (0:ℝ)).Nonempty from ⟨1,by norm_num⟩)
    obtain ⟨p,pr,pt,pv⟩:=(vals lo gl t rt le_rfl).nonempty
    obtain ⟨q,qr,qt,qv⟩:=(vals hi gh t rt le_rfl).nonempty
    refine ⟨p,⟨pr,pt⟩,q,⟨qr,qt⟩,?_⟩
    rw [pv,qv]
    intro same
    have im:=congrArg Complex.im same
    simp at im
    exact (lt_trans neg pos).ne im
  let T:=H '' {z∈Ω|deriv H z=0}
  have count:T.Countable:=original_analytic_height_has_only_countably_many_complex_critical_values
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (complex_open_annulus_isPreconnected rp.le) hol non
  let bad:=Complex.im '' T
  have bc:bad.Countable:=count.image _
  refine ⟨G∩badᶜ,gg.inter bc.isGδ_compl,Dense.inter_of_Gδ gg bc.isGδ_compl gd (bc.dense_compl ℝ),?_⟩
  intro y hy w
  apply cofinally_infinite_simple_fibers_force_negative_divergence_of_annular_logarithmic_turning rp rt hol w
  · intro z zr zt eq crit
    apply hy.2
    refine ⟨H z,⟨z,⟨⟨zr,zt⟩,crit⟩,rfl⟩,?_⟩
    simp [eq,w]
  · exact fun b hb=>vals y hy.1 b hb.1 hb.2.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_fixed_original_physical_height_plane_has_residual_conormal_centers_with_unbounded_negative_angular_turning
