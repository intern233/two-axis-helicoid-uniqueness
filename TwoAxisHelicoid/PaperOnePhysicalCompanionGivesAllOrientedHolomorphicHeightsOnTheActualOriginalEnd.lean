import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
import TwoAxisHelicoid.PaperRealConjugateCauchyRiemann
import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In a single induced complex structure the physical position and the
same globally defined conjugate vector furnish genuinely holomorphic
complex heights in every spatial direction. The physical conormal law
uses the original material parametrizations, independently of this atlas. -/
theorem PaperSurface.original_end_has_one_physical_companion_and_simultaneously_holomorphic_heights
    (s:PaperSurface):
    ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀q,‖coordinateToEuclidean (R q)‖=1) ∧
      (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∃T:ChartedSpace ℂ s.carrier,letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧ (∀e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        ∀m:E3,∀p∉K,let H:=fun q:s.carrier=>
          ((inner ℝ m (coordinateToEuclidean (s.position q)):ℝ):ℂ)+I*((inner ℝ m (coordinateToEuclidean (Y q)):ℝ):ℂ)
          AnalyticAt ℂ (H ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p):=by
  let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
  let e₀:=fun p:s.carrier=>chartAt ℂ p
  have original(q:s.carrier):DifferentiableAt ℝ (s.position ∘ (e₀ q).symm) ((e₀ q) q):=
    (s.regular_charts q _ ((e₀ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)
  have original_inv(q:s.carrier):(e₀ q).symm ((e₀ q) q)=q:=(e₀ q).left_inv (mem_chart_source ℂ q)
  obtain ⟨compact,S,cm,N,cont,unit,normal,charts,Y,geom⟩:=s.raw_end_has_oriented_global_isometric_conjugate
  let _:=S
  let _:=cm
  have orth:=harmonic_atlas_normal_orthogonal_all_real_parameters (E:=ℂ) s.closedEmbedding.isEmbedding charts normal
  refine ⟨K,Y,N,compact,coordinateToEuclidean.continuous.comp cont,?_,?_,?_,S,cm,charts,?_⟩
  · intro q
    have eq:=disk_cartesian_inner (N q) (N q)
    rw [real_inner_self_eq_norm_sq,unit] at eq
    nlinarith only [eq,norm_nonneg (coordinateToEuclidean (N q))]
  · intro q v
    have o:=orth (e₀ q).symm ((e₀ q) q) (original q) v
    rw [original_inv] at o
    exact (disk_cartesian_inner _ _).trans o
  · intro p u off Xd
    let e:=chartAt ℂ (p u)
    let z:=e (p u)
    let X:=s.position ∘ e.symm
    have xu:p u∈e.source:=mem_chart_source ℂ _
    have zt:z∈e.target:=e.map_source xu
    have inv:e.symm z=p u:=e.left_inv xu
    have reg:RegularImmersionChart s.position e:=by
      intro w wz
      have d:=charts e (chart_mem_atlas ℂ (p u)) w wz
      exact ⟨(analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (d.1 j))).contDiffAt.of_le le_top,d.2.2⟩
    obtain ⟨r,rp,_,data⟩:=geom (p u)
    have ofz:e.symm z∉K:=by rw [inv];exact off
    obtain ⟨Yd,_,iso⟩:=data z (mem_ball_self rp) ofz
    obtain ⟨D,cd,df⟩:=embedded_surface_parameter_chart_derivative s.closedEmbedding.isEmbedding reg xu Xd.hasFDerivAt
    have pt:ContinuousAt p u:=s.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr Xd.continuousAt
    have same:Y ∘ p=ᶠ[𝓝 u](Y ∘ e.symm) ∘ (e ∘ p):=by
      filter_upwards [pt.eventually (e.open_source.mem_nhds xu)] with v hv
      exact (congrArg Y (e.left_inv hv)).symm
    have yy:=(Yd.hasFDerivAt.comp u cd).congr_of_eventuallyEq same
    have n:N (p u)=harmonicChartNormal X z:=inv ▸ normal e (chart_mem_atlas ℂ (p u)) z zt
    have hd:=charts e (chart_mem_atlas ℂ (p u)) z zt
    have an:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (hd.1 j))
    refine ⟨yy.differentiableAt,?_⟩
    intro v
    rw [yy.fderiv,← df,n]
    change fderiv ℝ (Y ∘ e.symm) z (D v)= -(harmonicChartNormal X z ⨯₃ fderiv ℝ X z (D v)) ∧ _
    refine ⟨?_,(iso (D v)).2⟩
    rw [(iso (D v)).1,harmonic_chart_cross_normal_action an hd.2.1 hd.2.2]
    simp only [neg_mul,map_neg]
    rfl
  · intro m p off H
    let e:=chartAt ℂ p
    let z:=e p
    let X:=s.position ∘ e.symm
    let V:=Y ∘ e.symm
    let P:RawSpatialCoordinates→L[ℝ]ℝ:=(innerSL ℝ m).comp coordinateToEuclidean.toContinuousLinearMap
    obtain ⟨r,rp,inside,data⟩:=geom p
    have ep:p∈e.source:=mem_chart_source ℂ p
    have zp:z∈e.target:=e.map_source ep
    have stays:∀ᶠ w in 𝓝 z,e.symm w∉K:=by
      change e.symm ⁻¹' Kᶜ ∈ 𝓝 z
      apply (e.symm.continuousAt zp).preimage_mem_nhds
      apply compact.isClosed.isOpen_compl.mem_nhds
      change e.symm (e p)∉K
      rwa [e.left_inv ep]
    have good:∀ᶠ w in 𝓝 z,w∈ball z r ∧ e.symm w∉K:=(show ∀ᶠ w in 𝓝 z,w∈ball z r from ball_mem_nhds z rp).and stays
    obtain ⟨d,dp,sub⟩:=Metric.mem_nhds_iff.mp good
    apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds (mem_ball_self dp))
    intro w hw
    have h:w∈ball z r ∧ e.symm w∉K:=sub hw
    have wd:=data w h.1 h.2
    have raw:=charts e (chart_mem_atlas ℂ p) w (inside h.1)
    have dx:DifferentiableAt ℝ X w:=(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (raw.1 j)).differentiableAt
    have h₁:=P.hasFDerivAt.comp w dx.hasFDerivAt
    have h₂:=P.hasFDerivAt.comp w wd.1.hasFDerivAt
    apply (physical_conjugate_pair_differentiableAt h₁ h₂ ?_).differentiableWithinAt
    intro t
    change P (fderiv ℝ V w t)= -P (fderiv ℝ X w (I*t))
    rw [(wd.2.2 t).1,neg_mul,map_neg,map_neg]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.original_end_has_one_physical_companion_and_simultaneously_holomorphic_heights
