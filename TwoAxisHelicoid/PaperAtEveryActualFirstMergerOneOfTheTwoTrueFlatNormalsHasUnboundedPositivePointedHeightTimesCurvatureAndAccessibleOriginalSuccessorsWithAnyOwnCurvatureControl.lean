import TwoAxisHelicoid.PaperEveryActualCurvatureNormalizedPointedPlaneAtARemoteGrowingControlCoreHasUnboundedRadiusTimesItsOwnTruePrincipalCurvature
import TwoAxisHelicoid.PaperEveryFirstMergerHasOneSameFilterEmbeddedPointedPlaneAtNewCoresInsideItsExpandingOneSidedIntrinsicBallCarryingAllMacroscopicTurnCountsAndTruePrincipalCurvature
import TwoAxisHelicoid.PaperAReciprocalEquatorialCurvatureBoundOnAnEntirePointedPlaneMakesFailureOfRadialDecayInEitherClosedHalfspaceEquivalentToUnboundedCurvatureTimesPositiveTranslatedHeightThere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- At every first merger, one fixed choice of the sign of the true flat-plane
normal gives arbitrarily large positive translated height-curvature products on
the same properly embedded pointed plane. These are accessible successors in
the actual original surface, with a full prescribed curvature window. -/
theorem every_first_merger_has_one_true_flat_normal_with_unbounded_positive_pointed_height_curvature_products_and_actual_upward_successors_with_arbitrary_own_scale_control
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃z∈D.P,inner ℝ z n=0 ∧ ‖z‖=1 ∧
    ∃(q:ℕ→s.carrier)(c S:ℕ→ℝ),(∀i,0<c i) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>W i (q i)) (D.l:Filter ℕ) (𝓝 z) ∧ Tendsto S (D.l:Filter ℕ) atTop ∧
      (∀ᶠ i in (D.l:Filter ℕ),κ i (q i)=c i ∧
        ∀v:s.carrier,HasShortPhysicalPath (W i) (q i) v (S i/2) → S i<‖X v‖ ∧ inner ℝ (W i v) n<(S i)⁻¹) ∧
      let b:=fun i=>a i*c i
      let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
      let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
      ∃(F:ℂ→E3)(A:CenteredOriginalPlaneCharts s q b D.l F),Topology.IsClosedEmbedding F ∧
        range F=materialSetTrace D.l (fun i=>range (Z i)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (D.l:Filter ℕ) ∧
        let k:=fun u:ℂ=>chartCurvatureScale (A.disk u).position 0
        k 0=1 ∧ (∀u:ℂ,k u≤2) ∧
        (∀(u:ℂ)(v:ℕ→s.carrier),Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 (F u)) →
          Tendsto (fun i=>μ i (v i)) (D.l:Filter ℕ) (𝓝 (k u))) ∧
        (∃γ>0,∃d>0,∀u:ℂ,d<‖F u‖→|inner ℝ (F u) n|<γ*‖F u‖→γ*‖F u‖*k u≤1) ∧
        (∀J:ℝ,∃u:ℂ,J<(1+‖F u‖)*k u) ∧
        ∃v:E3,(v=n ∨ v= -n) ∧
          ∀H:ℝ,∀R>0,∃u:ℂ,0<k u ∧ 8*R<(inner ℝ (F u) v-H)*k u ∧
            ∀ᶠ i in (D.l:Filter ℕ),∃w:s.carrier,k u/2<μ i w ∧ H+(inner ℝ (F u) v-H)/4< inner ℝ (Z i w) v ∧
              HasShortPhysicalPath (Z i) (q i) w (2*max ‖u‖ (4*R/k u)) ∧
              ∀y:s.carrier,HasShortPhysicalPath (Z i) w y (R/μ i w)→H< inner ℝ (Z i y) v ∧ μ i y≤2*μ i w:=by
  intro X W κ
  obtain ⟨n,sign,plane,z,sz,lev,zu,q,c,S,cp,cg,qz,sg,ball,pairs,cap,F,A,emb,trace,f0,lim,k0,cv⟩:=every_first_merger_has_one_embedded_pointed_plane_on_its_original_filter_with_all_macroscopic_turn_counts_exact_principal_curvature_and_growing_one_sided_balls D flat normal
  refine ⟨n,sign,plane,z,sz,lev,zu,q,c,S,cp,cg,qz,sg,ball,?_⟩
  intro b Z μ
  refine ⟨F,A,emb,trace,f0,lim,?_⟩
  intro k
  have bp(i:ℕ):0<b i:=mul_pos (D.marks.positive i) (cp i)
  let t:=fun (u:ℂ)(i:ℕ)=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • u)
  have loc(u:ℂ):Tendsto (fun i=>Z i (t u i)) (D.l:Filter ℕ) (𝓝 (F u)):=(lim.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ u)
  have kb(u:ℂ):k u≤2:=by
    apply le_of_tendsto (cv u (t u) (loc u))
    filter_upwards [cap (‖F u‖+1) (by positivity),(loc u).norm.eventually_lt_const (by linarith:‖F u‖<‖F u‖+1)] with i h near
    exact h _ near
  obtain ⟨γ,gp,angles⟩:=actual_macroscopic_graph_cores_on_any_nonzero_flat_level_have_a_pointed_equatorial_cone_excluding_all_large_radius_times_curvature_seeds
  obtain ⟨τ,tp,raw⟩:=angles 24 (by norm_num)
  obtain ⟨σ,L,C,U,σp,st,lp,c1,_,graphs⟩:=pairs (j:=24) le_rfl τ tp
  have nz:z≠0:=norm_ne_zero_iff.mp (by rw [zu];norm_num)
  obtain ⟨d,dp,get⟩:=raw s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz lev plane lp σp st (zero_lt_one.trans_le c1)
  have cone:=get q c cp cg qz (graphs.mono (fun i h=>by obtain ⟨g,_⟩:=h;exact ⟨0,⟨g.first⟩⟩))
  have posEq(i:ℕ)(w:s.carrier):c i • (W i w-W i (q i))=Z i w:=by
    simp only [W,Z,b,←smul_sub,smul_smul,mul_comm (c i) (a i)]
  have cur(i:ℕ)(w:s.carrier):μ i w=κ i w/c i:=by
    have h:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
    have h':=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 w
    simp only [sub_zero] at h h'
    change surfaceCurvatureScale (fun v=>b i • s.position v) w=surfaceCurvatureScale (fun v=>a i • s.position v) w/c i
    rw [h,h',div_div]
  have con(u:ℂ)(big:d<‖F u‖)(ang:|inner ℝ (F u) n|<γ*‖F u‖):γ*‖F u‖*k u≤1:=by
    by_contra! viol
    have factor:0<γ*‖F u‖:=(abs_nonneg _).trans_lt ang
    have below:1/(γ*‖F u‖)<k u:=(div_lt_iff₀ factor).mpr (by rwa [mul_comm])
    obtain ⟨v,hv,less⟩:=exists_between below
    have near:Tendsto (fun i=>c i • (W i (t u i)-W i (q i))) (D.l:Filter ℕ) (𝓝 (F u)):=(loc u).congr (fun i=>(posEq i _).symm)
    have lower:∀ᶠ i in (D.l:Filter ℕ),v≤κ i (t u i)/c i:=((cv u (t u) (loc u)).eventually_const_lt less).mono fun i h=>(cur i _ ) ▸ h.le
    have bound:=cone _ big ang (t u) near lower
    have fail:= (div_lt_iff₀ factor).mp hv
    linarith only [bound,fail,mul_comm v (γ*‖F u‖)]
  have unbounded:=the_actual_principal_curvature_of_every_remote_growing_control_pointed_plane_has_unbounded_regularized_radius_product s D.l D.marks.positive cp (D.marks.shrinks.mono_left D.finer) cg q nz qz (ball.mono fun _ h=>h.1) cap trace cv
  refine ⟨k0,kb,cv,⟨γ,gp,d,dp,con⟩,unbounded,?_⟩
  let Good: E3→Prop:=fun v=>∀H:ℝ,∀B>0,∃u:ℂ,0≤ inner ℝ (F u) v ∧ 0<k u ∧ B<(inner ℝ (F u) v-H)*k u
  have choose:∃v:E3,(v=n ∨ v= -n) ∧ Good v:=by
    have dich(v:E3)(signv:v=n ∨ v= -n):=(a_bounded_curvature_field_with_an_equatorial_reciprocal_bound_either_decays_radially_throughout_the_chosen_halfspace_or_has_unbounded_positive_translated_height_curvature F k (fun _=>Real.sqrt_nonneg _) kb dp gp con v signv)
    rcases dich n (Or.inl rfl) with ⟨C,_,pos⟩|up
    · rcases dich (-n) (Or.inr rfl) with ⟨P,_,neg⟩|down
      · obtain ⟨u,high⟩:=unbounded (max C P)
        rcases le_total 0 (inner ℝ (F u) n) with above|below
        · exact False.elim (not_lt_of_ge ((pos u above).trans (le_max_left C P)) high)
        · have low:=neg u (by rw [inner_neg_right];exact neg_nonneg.mpr below)
          exact False.elim (not_lt_of_ge (low.trans (le_max_right C P)) high)
      · exact ⟨-n,Or.inr rfl,down⟩
    · exact ⟨n,Or.inl rfl,up⟩
  obtain ⟨v,signv,up⟩:=choose
  refine ⟨v,signv,?_⟩
  intro H R rp
  obtain ⟨u,_,kp,high⟩:=up H (8*R) (by positivity)
  have vu:‖v‖=1:=by rcases signv with rfl|rfl;exact plane.1;rw [norm_neg,plane.1]
  exact ⟨u,kp,high,A.a_positive_height_curvature_product_on_the_actual_pointed_plane_gives_a_short_original_successor_with_any_own_scale_intrinsic_control_paid_by_that_product bp emb.isEmbedding lim trace cap u v vu H R rp kp high⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_true_flat_normal_with_unbounded_positive_pointed_height_curvature_products_and_actual_upward_successors_with_arbitrary_own_scale_control

