import TwoAxisHelicoid.PaperTheExactInitiallyDetachedMaterialSeedOfAnyFirstMergerHasItsOwnUniformPositiveRadiusNormalProjectionDiskAcrossTheNormalizedOrigin
import TwoAxisHelicoid.PaperRawOriginalIntrinsicCurvatureControlTrapsEverySmallConnectedComponent
import TwoAxisHelicoid.PaperCompactImmersedGaussCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Manifold Bundle Matrix InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- Even at the singular spatial origin the designated material seed alone has a fixed-size regular conformal chart, with uniform holomorphic Gauss bound and exact derivative at every point. -/
theorem every_initially_detached_first_merger_seed_has_its_own_uniformly_sized_centered_conformal_material_gauss_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a) :
    ∃ μ:ℝ,0<μ ∧ ∀ᶠ i:ℕ in atTop, let p:=D.point i
      ∃(F:ℂ→s.carrier)(G:ℂ→ℂ),F 0=p ∧
        (∀z∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
        AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
        ∀z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧
          HasFDerivAt (fun z=>(μ*a i) • (s.position (F z)-s.position p))
            (nullRealDerivative (finiteGaussTriple (G z) 1)) z := by
  obtain ⟨k,C,kp,cp,est⟩:=original_noncore_pieces_have_universal_center_curvature
  obtain ⟨B,bp,rows⟩:=est s core
  let X:=coordinateToEuclidean ∘ s.position
  let e:=min k 1
  have ep : 0<e:=lt_min kp zero_lt_one
  have ek : e≤k := min_le_left _ _
  have e1 : e≤1 := min_le_right _ _
  let μ := 8/e+C+1
  have hp : 0<μ := by dsimp only [μ];positivity
  have h8 : 8≤μ*e := (div_le_iff₀ ep).mp (by dsimp only [μ];linarith only [cp])
  have hμ : C≤μ := by
    have h:0<8/e:=by positivity
    dsimp only [μ];linarith only [h]
  refine ⟨μ,hp,?_⟩
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  have isom(q:s.carrier)(v w:TangentSpace 𝓘(ℝ,ℂ) q): inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X q v) (mvfderiv 𝓘(ℝ,ℂ) X q w)=g.inner q v w:=rfl
  filter_upwards [D.shrinks.eventually_lt_const (one_div_pos.mpr bp),D.collapsed.norm.eventually_lt_const (show ‖(0:E3)‖<e/4 by rw [norm_zero];positivity)] with i small cent
  let p:=D.point i
  have ap:=D.positive i
  let r:=1/(μ*a i)
  have rp : 0<r := by dsimp only [r];positivity
  have req : μ*a i*r=1 := by dsimp only [r];field_simp
  have big : B≤1/(a i) := (le_div_iff₀ ap).mpr (by have h:=(lt_div_iff₀ bp).mp small;linarith only [mul_comm (a i) B,h])
  have balls : X ⁻¹' ball 0 (1/a i)=(fun q=>a i • X q) ⁻¹' ball 0 1 := by
    ext q
    change dist (X q) 0<1/a i ↔ dist (a i • X q) 0<1
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg ap.le,lt_div_iff₀ ap,mul_comm]
  have miss : p∉connectedComponentIn (X ⁻¹' ball 0 (1/a i)) core := by rw [balls];exact fun h=>(lt_irrefl 1) ((D.exactOpen i 1).mp h)
  change ‖a i • X p‖<e/4 at cent
  rw [norm_smul,Real.norm_of_nonneg ap.le] at cent
  have smallr : 2*r*a i ≤ e/4 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [req,h8]
  have inside(w:s.carrier)(hw:dist (X w) (X p)≤2*r) : ‖X w‖<e/(a i) := by
    have tri:=dist_triangle (X w) (X p) 0
    simp only [dist_zero_right] at tri
    apply (lt_div_iff₀ ap).mpr
    nlinarith only [smallr,cent,mul_le_mul_of_nonneg_right hw ap.le,mul_le_mul_of_nonneg_right tri ap.le,ep]
  have estq(q:s.carrier)(near:riemannianEDistOf g p q≤ENNReal.ofReal r):surfaceCurvatureScale s.position q≤2*(μ*a i):=by
    obtain ⟨γ,K,cap,lip⟩:=has_short_physical_path_of_intrinsic_distance g X s.physical_position_smooth_immersion.1 (fun q v=>isom q v v) p q (by positivity : 0<2*r) (near.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [rp])))
    have close(t:unitInterval):dist (X (γ t)) (X p)≤2*r:=by
      have h:=lip.dist_le_mul t 0
      simp only [Function.comp_apply,γ.source] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (show dist t 0≤1 by change dist (t:ℝ) 0≤1;rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1];exact t.property.2) K.2).trans (by simpa using cap))
    have subset : range γ⊆X ⁻¹' ball 0 (1/a i) := by
      rintro _ ⟨t,rfl⟩
      exact mem_ball_zero_iff.mpr ((inside _ (close t)).trans_le (div_le_div_of_nonneg_right e1 ap.le))
    have inV : q∈connectedComponentIn (X ⁻¹' ball 0 (1/a i)) p := ((isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ subset) ⟨1,γ.target⟩
    have pn : p∈X ⁻¹' ball 0 (1/a i) := subset ⟨0,γ.source⟩
    have qd : dist (X q) (X p)≤2*r:=by simpa only [γ.target] using close 1
    have bound:=rows (1/a i) big q (by change ‖X q‖<k*(1/a i);rw [←div_eq_mul_one_div];exact (inside q qd).trans_le (div_le_div_of_nonneg_right ek ap.le)) (by intro qc;exact miss (by rw [(connectedComponentIn_eq qc).trans (connectedComponentIn_eq inV).symm];exact mem_connectedComponentIn pn))
    change surfaceCurvatureScale s.position q≤C/(1/a i) at bound
    rw [one_div,div_inv_eq_mul] at bound
    exact bound.trans (by nlinarith only [mul_le_mul_of_nonneg_right hμ ap.le,mul_pos hp ap])
  have compact : IsCompact {q | riemannianEDistOf g p q≤ENNReal.ofReal (2*r)} := by
    have pr:IsProperMap X:=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
    apply (pr.isCompact_preimage (isCompact_closedBall (X p) (2*r))).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed _ p (by positivity))
    intro q near
    have h:=(isometric_immersion_edist_le_pullback g s.physical_position_smooth_immersion.1 (fun q v=>isom q v v) p q).trans near
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact mem_closedBall.mpr ((dist_comm _ _).trans_le h)
  exact immersed_gauss_coordinate_of_compact_ball_and_curvature g s.position s.smooth isom s.regular_charts s.minimal (minimal_nonpos_curv_sectional g s.smooth isom s.regular_charts s.minimal) p (a:=μ*a i) (R:=r) (mul_pos hp ap) rp req.ge compact estq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_initially_detached_first_merger_seed_has_its_own_uniformly_sized_centered_conformal_material_gauss_disk
