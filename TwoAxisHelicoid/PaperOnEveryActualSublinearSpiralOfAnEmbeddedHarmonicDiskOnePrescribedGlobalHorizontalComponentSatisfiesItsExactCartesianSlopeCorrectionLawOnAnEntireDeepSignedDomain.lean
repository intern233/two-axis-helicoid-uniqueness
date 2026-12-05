import TwoAxisHelicoid.PaperOneActualGlobalHolomorphicHorizontalComponentHasQuadraticallySmallSlopeOnEveryPointOfAnEntireConnectedTrueMaterialLogarithmicSheet
import TwoAxisHelicoid.PaperEverySignedQuadraticAngularDomainIsConnectedAndAnyGivenShallowerInteriorSignedDomainHasAGlobalContinuousExtensionOfItsActualParametrizedSectionsIntoTheSameLeaf
import TwoAxisHelicoid.PaperEverySublinearPositivePhysicalSectionInExponentialProjectionCoordinatesSatisfiesTheActualAnalyticMinimalGraphEquationAboveAUniformLogarithmicRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_any_true_primary_sublinear_spiral_of_a_given_embedded_harmonic_disk_one_fixed_global_horizontal_component_satisfies_its_exact_quadratic_slope_correction_law_throughout_a_deep_signed_domain
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k τ ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(V E:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>V (w:ℂ))=D.atlas.leaf x)
    (geo:∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=materialHorizontalLogProjection R z ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    ∃S≥(1:ℝ),∃A B:ℂ→ℂ,∃α β F:E3→ℂ,AnalyticOnNhd ℂ A complexUnitDisk ∧ AnalyticOnNhd ℂ B complexUnitDisk ∧
      (∀w∈complexUnitDisk,A w=α (V w) ∧ B w=β (V w) ∧ P (V w)=A w+starRingEnd ℂ (B w)) ∧ ContinuousOn α (D.atlas.leaf x) ∧ ContinuousOn β (D.atlas.leaf x) ∧
      (F=α ∨ F=fun q=>starRingEnd ℂ (β q)) ∧
      ∀z∈primarySignedAngularDomain S k,z∈U ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ DifferentiableAt ℝ (F ∘ E) z ∧
        ∀w:ℂ,fderiv ℝ (F ∘ E) z w=horizontalGraphConjugateError (materialCartesianSlopeOfLogHeight h R z) (w*materialHorizontalLogProjection R z):=by
  intro P U h ce all
  obtain ⟨X,_,_,jet⟩:=every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius D flat normal rp ep (by norm_num:(5/8:ℝ)<1)
  obtain ⟨S,s1,sx,c,inc,fixed⟩:=inside_each_signed_parabolic_domain_an_arbitrarily_far_narrower_signed_domain_admits_a_global_continuous_same_leaf_extension_of_every_original_continuous_section lp sg tk X
  let W:=primarySignedAngularDomain S k
  let Y:ℂ→E3:=E ∘ c
  have cy:Continuous Y:=ce.comp_continuous c.continuous inc
  have land(t:ℂ):Y t∈range (fun w:complexUnitDisk=>V (w:ℂ)):=ran ▸ (all _ (inc t)).1
  have inU(z:ℂ)(zw:z∈W):z∈U:=fixed z zw ▸ inc z
  have yE(z:ℂ)(zw:z∈W):Y z=E z:=congrArg E (fixed z zw)
  have op:=primarySignedAngularDomain_open S k
  have eq(z:ℂ)(zw:z∈W):Y=ᶠ[𝓝 z] E:=by filter_upwards [op.mem_nhds zw] with t ht using yE t ht
  have field:=jet x xr nf (primarySignedAngularDomain_open L k) E ce (by
    intro z hz
    obtain ⟨m,p,ht⟩:=all z hz
    exact ⟨m,p,by change h z∈Ioc (0:ℝ) (ε*R*Real.exp ((5/8)*z.re));simpa only [show (5/8)*z.re=5*z.re/8 by ring] using ht⟩)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have graph(z:ℂ)(zu:z∈U):E z=concentrationPlaneInclusion flat.1 (materialHorizontalLogProjection R z)+h z • n:=by
    have b:=(dec (E z)).symm
    rw [show concentrationPlaneProjection flat.1 (E z)=_ from (all z zu).2.1] at b
    exact b
  have height(z:ℂ)(zw:z∈W):ContDiffAt ℝ ∞ h z:=by
    have sm:=(field z (inU z zw) (sx.trans (primarySignedAngularDomain_real zw))).1.contDiffAt (n:=∞)
    have eh:(fun w=>inner ℝ (E w) n/R*R)=h:=funext fun w=>div_mul_cancel₀ _ rp.ne'
    exact eh ▸ sm.mul contDiffAt_const
  have space(z:ℂ)(zw:z∈W):ContDiffAt ℝ ∞ E z:=by
    have g: E=ᶠ[𝓝 z] (fun w=>concentrationPlaneInclusion flat.1 (materialHorizontalLogProjection R w)+h w • n):=by filter_upwards [(primarySignedAngularDomain_open L k).mem_nhds (inU z zw)] with w hw using graph w hw
    have pr:ContDiffAt ℝ ∞ (materialHorizontalLogProjection R) z:=by unfold materialHorizontalLogProjection; fun_prop
    exact ((((concentrationPlaneInclusion flat.1).contDiff.contDiffAt.comp z pr).add ((height z zw).smul contDiffAt_const))).congr_of_eventuallyEq g
  obtain ⟨A,B,α,β,aa,ab,abrep,cα,cβ,phys⟩:=every_embedded_harmonic_physical_disk_has_two_global_holomorphic_horizontal_coordinates_whose_sum_with_conjugation_is_its_actual_projection V P (D.atlas.leaf x) emb ran (fun z hz=>(geo z hz).1)
  have both(w:ℂ)(hw:w∈complexUnitDisk):A w=α (V w) ∧ B w=β (V w) ∧ P (V w)=A w+starRingEnd ℂ (B w):=by
    obtain ⟨a,b⟩:=abrep w hw
    have mem:V w∈D.atlas.leaf x:=ran ▸ ⟨(⟨w,hw⟩:complexUnitDisk),rfl⟩
    exact ⟨a,b,by rw [a,b];exact phys _ mem⟩
  obtain ⟨F,orientation,form⟩:=one_and_the_same_physical_horizontal_conjugate_component_has_the_exact_quadratic_slope_differential_everywhere_on_an_entire_connected_true_logarithmic_graph flat.1 V Y A B α β h rp emb geo aa ab both cy land W op (primarySignedAngularDomain_preconnected (zero_lt_one.trans_le s1) sg tk)
    (fun z hz=>⟨(space _ hz).congr_of_eventuallyEq (eq _ hz),(height _ hz).differentiableAt (by simp)⟩) (fun z hz=>(yE _ hz).trans (graph _ (inU _ hz)))
  refine ⟨S,s1,A,B,α,β,F,aa,ab,both,cα,cβ,orientation,?_⟩
  intro z hz
  have same:F ∘ E=ᶠ[𝓝 z] F ∘ Y:=by filter_upwards [eq z hz] with w h using congrArg F h.symm
  obtain ⟨dif,diff⟩:=form z hz
  exact ⟨inU _ hz,space _ hz,(height _ hz).differentiableAt (by simp),dif.congr_of_eventuallyEq same,fun w=>by rw [show fderiv ℝ (F ∘ E) z=fderiv ℝ (F ∘ Y) z from same.fderiv_eq];exact diff w⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_true_primary_sublinear_spiral_of_a_given_embedded_harmonic_disk_one_fixed_global_horizontal_component_satisfies_its_exact_quadratic_slope_correction_law_throughout_a_deep_signed_domain
