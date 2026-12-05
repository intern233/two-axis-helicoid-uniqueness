import TwoAxisHelicoid.PaperTheDesignatedActualOriginalAnchoredSpiralAndEveryOneOfItsMaterialRayMarksPersistUnderAnyFurtherPositiveMagnificationAndAnySmallerOuterCut
import TwoAxisHelicoid.PaperEveryTrueOneSidedPhysicalPathWindowAroundAnAlignedOriginalMacroscopicSpiralCoreForcesTheEntireCentralAngularPartOfItsSpecifiedSpiralToCollapseOntoTheActualCeilingAtEveryFixedInteriorRadius
import TwoAxisHelicoid.PaperAOneSidedIntrinsicWindowAroundTheOwnCoreOfEverySufficientlyShallowFixedTurnMacroscopicSpiralAlignsItsActualFrameWithTheSupportingPlaneUniformlyOverAllSmallInnerRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
theorem a_higher_curvature_original_spiral_anchored_within_vanishing_scaled_material_distance_of_a_moving_mark_flattens_on_every_finite_magnified_radius_if_all_finite_true_path_windows_have_a_vanishing_one_sided_ceiling :
    ∃W>0,∀{s:PaperSurface}{l:Filter ℕ}{a c ℓ d G:ℕ→ℝ}{p r:ℕ→s.carrier}{n:E3}{N:ℕ}{L σ:ℝ},
    (∀i,0<a i)→Tendsto c l atTop→Tendsto G l atTop→Tendsto d l (𝓝 0)→(∀ᶠ i in l,0<ℓ i)→
    Tendsto (fun i=>c i*ℓ i) l (𝓝 0)→1≤N→0<L→0≤σ→σ^2≤1/4→σ*(2+2*Real.pi*(N:ℝ))≤1/8→‖n‖=1→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>c i • (X i q-X i (p i))
    Tendsto (fun i=>Z i (r i)) l (𝓝 0)→(∀ᶠ i in l,HasShortPhysicalPath (X i) (p i) (r i) (d i/c i))→
    (∀ᶠ i in l,∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (G i/c i)→inner ℝ (Z i v) n<(G i)⁻¹)→
    ∀R>0,∃K>0,∀η>0,∀ᶠ i in l,∀b:ℝ,∀H:OriginalAnchoredBlowupGraph (X i) (fun v=>a i • s.position v) (r i) (ℓ i) L N σ b,
      ∀θ∈Ioo (H.α+W) (H.α+2*Real.pi*(N:ℝ)-W),let v:=H.Ψ (⟨Real.log (R/c i),θ⟩:ℂ)
        |inner ℝ (Z i v) n|<η ∧ HasShortPhysicalPath (X i) (p i) v (K/c i):=by
  obtain ⟨W,wp,flatten⟩:=a_one_sided_true_physical_path_window_of_fixed_budget_around_an_aligned_macroscopic_spiral_core_forces_all_its_central_rays_at_each_fixed_interior_radius_into_an_arbitrarily_thin_band_below_the_physical_ceiling
  refine ⟨W,wp,?_⟩
  intro s l a c ℓ d G p r n N L σ ap cg gg dz lp lz count Lp sn small tiny unit X Z location track cap R rp
  let B:=Real.exp (Real.log R+W+1)
  have bp:0<B:=Real.exp_pos _
  have room:Real.log R+W<Real.log B:=by rw [show Real.log B=Real.log R+W+1 from Real.log_exp _];linarith
  have rb:R<B:=(Real.log_lt_log_iff rp bp).mp (by linarith only [room,wp])
  let F:=2*((4*Real.pi*(N:ℝ)+2*Real.exp 1+4)*B+1)
  have fp:0<F:=by dsimp only [F];positivity
  refine ⟨2*F,mul_pos (by norm_num) fp,?_⟩
  intro η ep
  obtain ⟨f,fpos,tilt⟩:=a_single_true_one_sided_physical_path_window_at_the_core_of_a_sufficiently_shallow_fixed_turn_anchored_spiral_aligns_its_actual_frame_with_the_physical_supporting_plane count bp sn small tiny
  obtain ⟨h,hp,near⟩:=flatten N sn small rp room bp (η/2) (half_pos ep)
  let A:=fun i (v:s.carrier)=>(c i*a i) • coordinateToEuclidean (s.position v)
  have sub(i:ℕ)(v:s.carrier):A i v-A i (p i)=Z i v:=by dsimp only [A,Z,X];rw [smul_sub,smul_smul,smul_smul]
  have vanish:Tendsto (fun i=>(G i)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp gg
  have zh:Tendsto (fun i=>inner ℝ (Z i (r i)) n) l (𝓝 0):=by simpa only [inner_zero_left] using location.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
  have delta:Tendsto (fun i=>|inner ℝ (Z i (r i)) n-(G i)⁻¹|) l (𝓝 0):=by simpa only [sub_zero,abs_zero] using (zh.sub vanish).abs
  filter_upwards [cg.eventually_gt_atTop 0,gg.eventually_gt_atTop (2*F),gg.eventually_gt_atTop 0,lp,lz.eventually_lt_const fpos,lz.eventually_lt_const hp,lz.eventually_lt_const rp,delta.eventually_lt_const fpos,delta.eventually_lt_const hp,vanish.eventually_lt_const (half_pos ep),dz.eventually_lt_const fp,cg.eventually_gt_atTop (B/L),track,cap] with i cp roomG gp pos ltf lth ltr af ah low di wide join roof
  intro b H
  obtain ⟨J,jt,jψ,jα,_⟩:=a_further_positive_magnification_and_a_smaller_outer_cut_preserve_the_actual_anchored_original_spiral_its_frame_all_its_ray_marks_and_its_own_short_inner_anchor s (ap i) cp pos Lp bp ((div_lt_iff₀ Lp).mp wide).le (r i) H
  have scale(u v:s.carrier):dist (A i u) (A i v)=c i*dist (X i u) (X i v):=by
    change dist ((c i*a i) • _) ((c i*a i) • _)=c i*dist (a i • _) (a i • _)
    rw [←smul_smul,←smul_smul,dist_smul₀,Real.norm_of_nonneg cp.le]
  have down(u v:s.carrier)(B:ℝ)(path:HasShortPhysicalPath (A i) u v B):HasShortPhysicalPath (X i) u v (B/c i):=by
    have e(x y:s.carrier):dist (X i x) (X i y)=(c i)⁻¹*dist (A i x) (A i y):=by rw [scale];field_simp
    simpa only [div_eq_inv_mul] using HasShortPhysicalPath.of_dist_scale (inv_pos.mpr cp) e path
  have travel(v:s.carrier)(path:HasShortPhysicalPath (A i) (r i) v F):HasShortPhysicalPath (X i) (p i) v ((2*F)/c i):=by
    have h:= (join.mono (div_le_div_of_nonneg_right di.le cp.le)).trans_double (down _ _ _ path)
    convert h using 1
    ring
  let Ht:=inner ℝ (A i (p i)) n+(G i)⁻¹
  have ht(v:s.carrier):inner ℝ (A i v) n-Ht=inner ℝ (Z i v) n-(G i)⁻¹:=by
    rw [←sub,inner_sub_left];dsimp only [Ht];ring
  have cut(v:s.carrier)(path:HasShortPhysicalPath (A i) (r i) v F):inner ℝ (A i v) n<Ht:=by
    have h:=roof v ((travel v path).mono (div_le_div_of_nonneg_right roomG.le cp.le))
    linarith only [ht v,h]
  have ca:=mul_pos cp (ap i)
  have clp:=mul_pos cp pos
  have ti:=tilt s ca (r i) clp ltf J unit Ht (by rw [ht];exact af) cut
  have close:=near s ca (r i) clp lth J unit ti Ht (by rw [ht];exact ah) cut
  intro θ ang v
  have angle:θ∈Ioo (J.α+W) (J.α+2*Real.pi*(N:ℝ)-W):=by rwa [jα]
  have eq:J.Ψ (⟨Real.log R,θ⟩:ℂ)=v:=by rw [jψ];change H.Ψ ((⟨Real.log R,θ⟩:ℂ)-(Real.log (c i):ℂ))=H.Ψ ⟨Real.log (R/c i),θ⟩;congr 1;apply Complex.ext <;> simp [Real.log_div rp.ne' cp.ne']
  have band:=close θ angle
  change |inner ℝ (A i (J.Ψ ⟨Real.log R,θ⟩)) n-Ht|<η/2 at band
  rw [eq,ht] at band
  have z:=abs_lt.mp band
  have dom:(⟨Real.log R,θ⟩:ℂ)∈almostFlatLogRegion (c i*ℓ i/4) B J.α N:=⟨Real.log_lt_log (div_pos clp (by norm_num)) (by linarith only [ltr,clp]),Real.log_lt_log rp rb,by linarith only [angle.1,wp],by linarith only [angle.2,wp]⟩
  have path:=all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation s ca clp (ltr.trans rb) small J _ dom
  refine ⟨abs_lt.mpr ⟨by linarith only [z.1,inv_pos.mpr gp,ep],by linarith only [z.2,low]⟩,?_⟩
  rw [←eq]
  exact travel _ path
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_higher_curvature_original_spiral_anchored_within_vanishing_scaled_material_distance_of_a_moving_mark_flattens_on_every_finite_magnified_radius_if_all_finite_true_path_windows_have_a_vanishing_one_sided_ceiling
