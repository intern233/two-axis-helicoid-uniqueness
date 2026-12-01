import TwoAxisHelicoid.PaperDilationCenteredDisks
import TwoAxisHelicoid.PaperSingularCurvaturePairs
import TwoAxisHelicoid.MinimalDiskMultiGraph
import TwoAxisHelicoid.CM4ThmII22
import TwoAxisHelicoid.CM1PropIII11

/-! Actual extended CM multigraphs near every nonzero blowdown singular
point. Their outer physical radius is uniform, while their inner radii
and centers converge to the singular point. A common limiting plane is
not presumed by this statement. -/
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

theorem paper_singular_blowdown_large_multigraphs (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n,0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {x : E3} (nonzero : x≠0)
    (singular : ∀ V∈𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n•coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun q => a n•s.position q) p)
    {ε : ℝ} {N : ℕ} (εp : 0<ε) (Np : 0<N) :
    ∃ L : ℝ, 0<L ∧ ∀ η : ℝ, 0<η → ∀ᶠ n in atTop,
      ∃ (p : s.carrier) (ρ₁ ρ₂ : ℝ)
        (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
        (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
        dist (a n•coordinateToEuclidean (s.position p)) x<η ∧
        0<ρ₁ ∧ ρ₁<η ∧ ρ₁<ρ₂ ∧ L≤ρ₂ ∧
        AlmostFlatMultigraph (fun q => a n•s.position q-a n•s.position p)
          (surfaceCurvatureScale (fun q => a n•s.position q)) T Ψ u ρ₁ ρ₂ α N ε ∧
        InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  obtain ⟨Ni,d,ω₁,εi,Ω,NNi,d1,ωd,εip,Ω1,extend⟩ :=
    cm1_theorem_0_3_of_propIII11 cm1_prop_III_1_1 N ε (by omega) εp
  have dp : 0<d := lt_of_lt_of_le zero_lt_one d1
  have ωp : 1<ω₁ := by linarith
  have Ωp : 0<Ω := by linarith
  have Nip : 0<Ni := lt_of_lt_of_le Np NNi
  obtain ⟨C,lo,hi,C1,_,_,_,initial⟩ := minimal_ball_disk_multigraph ωp εip Nip
  obtain ⟨B,Bp,disks⟩ := paper_dilated_centered_disks s
  let t := ‖x‖/20
  have xp : 0<‖x‖ := norm_pos_iff.mpr nonzero
  have tp : 0<t := by dsimp [t]; positivity
  refine ⟨4*t/Ω,by positivity,?_⟩
  intro η ηp
  let δ := min (t/Ω) (min t (min (η/(d+1)) η))
  have δp : 0<δ := by dsimp [δ]; positivity
  have δΩ : δ≤t/Ω := min_le_left _ _
  have δt : δ≤t := (min_le_right _ _).trans (min_le_left _ _)
  have δd : δ≤η/(d+1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have δη : δ≤η := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have limit : Tendsto (fun n => a n*B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
  have smallCore : ∀ᶠ n in atTop,a n*B<t := (tendsto_order.mp limit).2 _ tp
  have pairs := paper_singular_blowdown_curvature_pairs s a positive singular
    (lt_of_lt_of_le zero_lt_one C1) δp
  filter_upwards [smallCore,pairs] with n core pair
  obtain ⟨p,r₀,rp,rδ,near,value,control⟩ := pair
  let Y := fun q => a n•s.position q
  let X := coordinateToEuclidean ∘ Y
  have normlower : ‖x‖-δ<‖a n•coordinateToEuclidean (s.position p)‖ := by
    have normdiff := norm_sub_norm_le x (a n•coordinateToEuclidean (s.position p))
    rw [← dist_eq_norm,dist_comm] at normdiff
    linarith
  have far : a n*B+5*t≤‖a n•coordinateToEuclidean (s.position p)‖ := by
    have xt : ‖x‖=20*t := by dsimp [t]; ring
    nlinarith
  obtain ⟨R,bounds,pin,disk,transverse⟩ := disks (a n) (positive n) t tp p far
  let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
  have regular (q : s.carrier) : RegularImmersionChart Y (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive n) 0
  have minimal (q : s.carrier) : coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q) q)=0 := by
    simpa only [Y,Function.comp_def,sub_zero] using
      coordinate_minimal_dilation_translation (positive n).ne' 0 (s.minimal q)
  have embedding : IsClosedEmbedding Y :=
    (Homeomorph.smulOfNeZero (a n) (positive n).ne').isClosedEmbedding.comp s.closedEmbedding
  have Xeq : X=(fun q => a n•coordinateToEuclidean (s.position q)) := by
    funext q; exact map_smul _ _ _
  have disk' : ThinSlabVerticalDisk s.carrier (fun q => Y q-Y p) V (R/2) 2 := by
    simpa only [V,Xeq,Y] using disk
  have pin' : p∈V := by simpa only [V,Xeq] using pin
  have curv (q : s.carrier) : surfaceCurvatureScale (fun q => Y q-Y p) q=
      surfaceCurvatureScale Y q := surfaceCurvatureScale_sub regular minimal p q
  have margin : 3*r₀<2*(R/2) := by nlinarith [bounds.1]
  have val : 2*surfaceCurvatureScale (fun q => Y q-Y p) p^2=C ^ 2 / r₀ ^ 2 := by
    rwa [curv]
  have ctrl (q : s.carrier) (_ : q∈V)
      (close : dist (coordinateToEuclidean (Y q-Y p)) 0≤r₀) :
      surfaceCurvatureScale (fun q => Y q-Y p) q≤
        2*surfaceCurvatureScale (fun q => Y q-Y p) p := by
    rw [curv,curv]
    apply control q
    simpa only [Y,map_sub,map_smul,dist_zero_right,dist_eq_norm,sub_zero] using close
  obtain ⟨ρ,T,Ψ₀,u₀,α₀,ρp,ρsmall,_,graph₀,injective₀,maps₀,anchor⟩ :=
    initial s.carrier (fun q => Y q-Y p) V (R/2) 2 disk' p r₀ pin' (sub_self _)
      rp margin val ctrl
  have graph₀' : AlmostFlatMultigraph (fun q => Y q-Y p) (surfaceCurvatureScale Y)
      T Ψ₀ u₀ ρ (ω₁*ρ) α₀ Ni εi := by
    refine ⟨graph₀.orthogonal,graph₀.continuous,graph₀.graph,graph₀.smooth,
      graph₀.minimal,graph₀.gradient,?_⟩
    intro w hw
    have bound := graph₀.curvature w hw
    rwa [curv] at bound
  have ρr : ρ<r₀ := by
    have h := (lt_div_iff₀ (by linarith : 0<ω₁)).mp ρsmall
    nlinarith
  have outer : 2*ω₁*Ω*ρ<R := by
    have h := (lt_div_iff₀ (by linarith : 0<ω₁)).mp ρsmall
    have hmul := mul_lt_mul_of_pos_left h (by positivity : 0<2*Ω)
    have δΩ' := (le_div_iff₀ Ωp).mp δΩ
    nlinarith [bounds.1,mul_le_mul_of_nonneg_left rδ Ωp.le]
  have edge (q : s.carrier) (hq : q∈frontier V) : X q∈sphere (X p) R := by
    have h := disk'.frontierOnSphere q hq
    simpa only [X,Function.comp_apply,mem_sphere,dist_zero_right,map_sub,dist_eq_norm,
      sub_zero,show 2*(R/2)=R by ring] using h
  have trans (q : s.carrier) (hq : dist (X q) (X p)=R) :
      ∃ b : s.carrier,q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
          X p-X q⟫≠0 := by
    simpa only [Xeq,Y] using transverse q (by simpa only [Xeq] using hq)
  have Rp : 0<R := lt_trans (by positivity) bounds.1
  obtain ⟨Ψ,u,α,_,_,graph,_,injective,_⟩ := extend s.carrier Y embedding regular minimal
    V p R ρ disk'.openV pin' Rp ρp disk'.closedDisk (connectedComponentIn_subset _ _) edge trans
    outer T Ψ₀ u₀ α₀ graph₀' (fun w hw => maps₀ hw) injective₀ anchor
  have innerOuter : d*ρ<R/Ω := by
    apply (lt_div_iff₀ Ωp).mpr
    have h := mul_le_mul_of_nonneg_right ωd (mul_nonneg Ωp.le ρp.le)
    nlinarith
  have smallInner : d*ρ<η := by
    have h := (le_div_iff₀ (by linarith : 0<d+1)).mp δd
    nlinarith [mul_lt_mul_of_pos_left ρr dp,mul_le_mul_of_nonneg_left rδ dp.le]
  exact ⟨p,d*ρ,R/Ω,T,Ψ,u,α,near.trans_le δη,mul_pos dp ρp,smallInner,innerOuter,
    (div_le_div_iff_of_pos_right Ωp).mpr bounds.1.le,graph,injective⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_singular_blowdown_large_multigraphs
