import TwoAxisHelicoid.PaperAnEntireCompactRegularHeightParameterWindowBoundsTheGlobalOriginalSectionComponentCount
import TwoAxisHelicoid.PaperARealHarmonicHeightHasAnEntirePuncturedClosedDiskOfRegularPointsOrAConstantGerm
import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The physical shell inside a multiplicity-one sampling ball cannot
meet arbitrarily many whole original level components when the
limiting harmonic height has a nonconstant germ.  The central critical
point is allowed. -/
theorem ActualRegularLimitPatch.nonconstant_single_material_sheet_has_a_shell_with_uniformly_few_whole_level_components
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L S:Set E3}{x:E3}
    (Q:ActualRegularLimitPatch s a l L x)(positive:∀i,0<a i)(finer:(l:Filter ℕ)≤atTop)(hx:x∈L\S)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀p,‖N p‖=1)
    (orth:∀q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x)
    {b D:ℝ}(bp:0<b)(dp:0<D)(lower:∀z∈closedBall (0:ℂ) D,b*‖z‖≤dist (coordinateToEuclidean (Q.position z)) x)
    (P:(Fin 3→ℝ)→L[ℝ]ℝ)(non:¬∀ᶠ w in 𝓝 (0:ℂ),P (Q.position w)=P (Q.position 0))
    {Z:Type*}[TopologicalSpace Z](e:s.carrier≃ₜZ)(X:Z→E3)(h:Z→ℝ)(c:ℝ)
    (posn:∀p,X (e p)=coordinateToEuclidean (s.position p))(height:∀p,h (e p)=P (s.position p)):
    let T:={p:Z|h p=c}
    ∃ρ:ℝ,0<ρ ∧ ∃n:ℕ,∀ᶠ i in (l:Filter ℕ),
      let seen:=connectedComponent '' {p:T|dist (a i • X p.val) x=ρ}
      seen.Finite ∧ seen.ncard≤n:=by
  intro T
  have hh:HarmonicAt (P ∘ Q.position) 0:=(Q.harmonic 0 (mem_ball_self (by norm_num))).comp_CLM P
  obtain ⟨r,rp,regular⟩:=(harmonic_height_is_locally_constant_or_differential_nonzero_on_a_punctured_closed_disk _ 0 hh).resolve_left non
  let d₀:=min D (min r (1/8192))
  have d₀p:0<d₀:=lt_min dp (lt_min rp (by norm_num))
  obtain ⟨d,ρ,ddp,dd,dom,ρp,covers⟩:=actual_single_sheet_patch_eventually_covers_all_nearby_points finer positive hx Q N nc unit orth single d₀p bp
    (fun z hz=>lower z (closedBall_subset_closedBall (min_le_left _ _) hz))
  have h0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  obtain ⟨η,ηp,_,near⟩:=locally_uniform_continuous_limit_controls_all_moving_values_in_a_single_ball
    isOpen_ball h0 (coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values)
    (coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0).continuousAt) (ρ/2) (half_pos ρp)
  let K:=closedBall (0:ℂ) d \ ball 0 η
  have ck:IsCompact K:=(isCompact_closedBall _ _).diff isOpen_ball
  have inside:K⊆ball 0 (1/4096:ℝ):=fun _ hw=>closedBall_subset_ball dom hw.1
  have crit(w:ℂ)(hw:w∈K):fderiv ℝ (P ∘ Q.position) w≠0:=by
    apply regular w (closedBall_subset_closedBall (dd.trans ((min_le_right _ _).trans (min_le_left _ _))) hw.1)
    intro eq
    exact hw.2 (eq ▸ mem_ball_self ηp)
  obtain ⟨n,labels⟩:=Q.compact_regular_height_windows_bound_the_count_of_original_physical_components positive P e e.continuous h c height K ck inside crit
  refine ⟨ρ/2,half_pos ρp,n,?_⟩
  filter_upwards [covers,near,labels] with i cov small bound
  have sub:connectedComponent '' {p:T|dist (a i • X p.val) x=ρ/2}⊆connectedComponent '' {p:T|∃z∈K,p.val=e (Q.parameter i z)}:=by
    apply image_mono
    intro p shell
    change dist (a i • X p.val) x=ρ/2 at shell
    let q:=e.symm p.val
    have eq:e q=p.val:=e.apply_symm_apply _
    have xpos:=posn q
    rw [eq] at xpos
    obtain ⟨z,zd,zq⟩:=cov q (by rw [←xpos,shell];linarith)
    refine ⟨z,⟨ball_subset_closedBall zd,?_⟩,(congrArg e zq).trans eq |>.symm⟩
    intro hz
    have lt:=small z hz
    change dist (coordinateToEuclidean (a i • s.position (Q.parameter i z))) (coordinateToEuclidean (Q.position 0))<ρ/2 at lt
    rw [Q.center,zq,map_smul,←xpos,shell] at lt
    exact (lt_irrefl _ lt)
  exact ⟨bound.1.subset sub,(ncard_le_ncard sub bound.1).trans bound.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.nonconstant_single_material_sheet_has_a_shell_with_uniformly_few_whole_level_components
