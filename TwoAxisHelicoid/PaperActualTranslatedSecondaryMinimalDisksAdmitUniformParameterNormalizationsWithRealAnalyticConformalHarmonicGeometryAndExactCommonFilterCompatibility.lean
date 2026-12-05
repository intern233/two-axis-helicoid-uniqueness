import TwoAxisHelicoid.PaperEveryMarkedPointOfASpatiallyCurvatureBoundedOriginalZoomHasAnActualCommonIndexConformalMinimalDiskWithUniformPhysicalChords
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.HarmonicImmersionReparametrization
import TwoAxisHelicoid.AmbientHarmonicImmersion
import TwoAxisHelicoid.ConformalDiskCover
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
structure SecondaryRegularPatch (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(L:Set E3)(x:E3) where
  disk:CenteredOriginalLimitDisk s q b l
  reparam:ℂ≃L[ℂ]ℂ
  maps:MapsTo reparam (ball (0:ℂ) (1/4096)) (ball 0 disk.radius)
  atCenter:coordinateToEuclidean (disk.position 0)=x
  within:∀u∈ball (0:ℂ) disk.radius,coordinateToEuclidean (disk.position u)∈L

namespace SecondaryRegularPatch
variable {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x y:E3}
def position (P:SecondaryRegularPatch s q b l L x):ℂ→Fin 3→ℝ:=P.disk.position ∘ P.reparam
theorem center (P:SecondaryRegularPatch s q b l L x):coordinateToEuclidean (P.position 0)=x:=by simpa only [position,Function.comp_apply,map_zero] using P.atCenter
theorem in_limit (P:SecondaryRegularPatch s q b l L x)(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):coordinateToEuclidean (P.position z)∈L:=P.within _ (P.maps hz)
theorem analytic (P:SecondaryRegularPatch s q b l L x):AnalyticOnNhd ℝ P.position (ball (0:ℂ) (1/4096)):=by
  intro z hz;exact (P.disk.analytic _ (P.maps hz)).comp ((P.reparam.toContinuousLinearMap.restrictScalars ℝ).analyticAt _)
theorem harmonic (P:SecondaryRegularPatch s q b l L x):HarmonicOnNhd P.position (ball (0:ℂ) (1/4096)):=by
  intro z hz;apply spatial_harmonic_of_coordinates;intro j
  exact harmonic_scalar_comp_analytic ((P.disk.harmonic _ (P.maps hz)).comp_CLM (ContinuousLinearMap.proj j)) (P.reparam.toContinuousLinearMap.analyticAt _)
theorem conformal (P:SecondaryRegularPatch s q b l L x)(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):ConformalCoordinateDerivatives P.position z:=
  conformalCoordinateDerivatives_comp_holomorphic (P.disk.analytic _ (P.maps hz)).differentiableAt P.reparam.toContinuousLinearMap.differentiableAt.hasDerivAt (P.disk.conformal _ (P.maps hz))
theorem regular (P:SecondaryRegularPatch s q b l L x)(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):Injective (fderiv ℝ P.position z):=by
  let T:=P.reparam.toContinuousLinearMap.restrictScalars ℝ
  have der:HasFDerivAt P.position ((fderiv ℝ P.disk.position (P.reparam z)).comp T) z:=(P.disk.analytic _ (P.maps hz)).differentiableAt.hasFDerivAt.comp z T.hasFDerivAt
  rw [der.fderiv]
  exact (P.disk.regular _ (P.maps hz)).comp P.reparam.injective
theorem meanCurvature_zero (P:SecondaryRegularPatch s q b l L x){z:ℂ}(hz:z∈ball (0:ℂ) (1/4096)):coordinateMeanCurvature P.position z=0:=by
  obtain ⟨len,ortho⟩:=(conformalCoordinateDerivatives_iff_dot (P.analytic z hz).differentiableAt).mp (P.conformal z hz)
  exact conformal_harmonic_coordinate_mean_curvature_zero (P.harmonic z hz) rfl len.symm ortho

theorem compatible (P:SecondaryRegularPatch s q b l L x)(bp:∀i,0<b i)(Q:SecondaryRegularPatch s q b l L y)
    {z w:ℂ}(zp:z∈ball (0:ℂ) (1/4096))(wq:w∈ball (0:ℂ) (1/4096))(same:P.position z=Q.position w)
    {U V:Set ℂ}(nu:U∈𝓝 z)(nv:V∈𝓝 w):
    ∃A B:Set ℂ,IsOpen A ∧ IsOpen B ∧ z∈A ∧ w∈B ∧ A⊆U ∧ B⊆V ∧
      InjOn P.position A ∧ InjOn Q.position B ∧ P.position '' A=Q.position '' B:=by
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  have emb(i):Topology.IsEmbedding (Y i):=(centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding
  have reg(i)(u:s.carrier):RegularImmersionChart (Y i) (chartAt ℂ u):=regular_chart_positive_dilation (s.regular_charts u) (bp i) (s.position (q i))
  have UU:P.reparam '' U∈𝓝 (P.reparam z):=(P.reparam.toHomeomorph.isOpenMap.image_mem_nhds) nu
  have VV:Q.reparam '' V∈𝓝 (Q.reparam w):=(Q.reparam.toHomeomorph.isOpenMap.image_mem_nhds) nv
  obtain ⟨A,B,oa,ob,za,wb,asu,bsv,ia,ib,im⟩:=embedded_minimal_c1_limits_compatible Y emb reg
    P.disk.parameter Q.disk.parameter isOpen_ball isOpen_ball P.disk.analytic Q.disk.analytic P.disk.harmonic Q.disk.harmonic
    P.disk.conformal Q.disk.conformal P.disk.regular Q.disk.regular P.disk.differentiable Q.disk.differentiable
    P.disk.derivatives Q.disk.derivatives P.disk.values Q.disk.values (P.maps zp) (Q.maps wq) same UU VV
  refine ⟨P.reparam ⁻¹' A,Q.reparam ⁻¹' B,oa.preimage P.reparam.continuous,ob.preimage Q.reparam.continuous,za,wb,?_,?_,ia.comp P.reparam.injective.injOn (fun _ h=>h),ib.comp Q.reparam.injective.injOn (fun _ h=>h),?_⟩
  · intro v hv;obtain ⟨u,hu,e⟩:=asu hv;exact P.reparam.injective e ▸ hu
  · intro v hv;obtain ⟨u,hu,e⟩:=bsv hv;exact Q.reparam.injective e ▸ hu
  · simpa only [position,Set.image_comp,P.reparam.surjective.image_preimage,Q.reparam.surjective.image_preimage] using im

def ofCenteredDisk (Q:CenteredOriginalLimitDisk s q b l)(center:coordinateToEuclidean (Q.position 0)=x)
    (inside:∀z∈ball (0:ℂ) Q.radius,coordinateToEuclidean (Q.position z)∈L):SecondaryRegularPatch s q b l L x:=by
  let c:ℂ:=Q.radius
  let T:ℂ→L[ℂ]ℂ:=c • ContinuousLinearMap.id ℂ ℂ
  have nz:c≠0:=Complex.ofReal_ne_zero.mpr Q.positive.ne'
  have inj:Injective T:=by intro v u eq;exact mul_left_cancel₀ nz (show c*v=c*u from eq)
  let E:ℂ≃L[ℂ]ℂ:=(LinearEquiv.ofBijective T.toLinearMap ⟨inj,LinearMap.surjective_of_injective (f:=T.toLinearMap) inj⟩).toContinuousLinearEquiv
  refine ⟨Q,E,?_,center,inside⟩
  intro z hz
  apply mem_ball_zero_iff.mpr
  change ‖c*z‖<Q.radius
  rw [norm_mul,show ‖c‖=Q.radius from (Complex.norm_real _).trans (Real.norm_of_nonneg Q.positive.le)]
  exact (mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp hz).trans (by norm_num: (1:ℝ)/4096<1)) Q.positive).trans_eq (mul_one _)
end SecondaryRegularPatch
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryRegularPatch.compatible
#print axioms TwoAxisHelicoid.Paper.SecondaryRegularPatch.meanCurvature_zero
