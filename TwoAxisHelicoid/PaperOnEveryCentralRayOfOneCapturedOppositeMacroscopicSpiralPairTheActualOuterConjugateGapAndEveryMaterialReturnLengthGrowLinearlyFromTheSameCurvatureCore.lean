import TwoAxisHelicoid.PaperTheTransverseRadialFluxOfTwoOppositeMaterialSheetsBoundsTheSumOfTheirTwoActualEndpointCompanionDistances
import TwoAxisHelicoid.PaperOneShortMaterialPathConnectsTheSpecifiedOppositeSpiralSheetPointsOnTheSameInnerRayThroughTheirOwnCapturedCore
import TwoAxisHelicoid.PaperEveryActualShortPhysicalPathControlsItsTrueEndConjugate
import TwoAxisHelicoid.PaperTheTrueInterleavedOriginalMacroscopicSheetsHaveSharpSmallVerticalSeparationOnEachCompleteTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- On each prescribed outer radius the same two sheets can be close in space while their actual conjugates differ by a macroscopic amount. Every true return path between the specified points is correspondingly long. -/
theorem every_prescribed_outer_radius_of_one_captured_opposite_spiral_pair_has_a_linear_companion_gap_and_forces_every_outer_material_return_to_be_long
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Q ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ hi cap:ℝ}{n:ℕ}(lp:0<ℓ)(room:6*ℓ≤L)
    (span:2*ℓ<hi)(rad:hi≤L/3)(turns:24≤n)(sp:0<σ)(slim:102400*σ≤1)
    (angular:2*Real.pi*(n:ℝ)*σ≤1/100)(P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {φ:ℝ}(direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi)(cp:0≤cap)
    (capture:∀w:s.carrier,dist (a • coordinateToEuclidean (s.position w)) (a • coordinateToEuclidean (s.position q))<8*ℓ →
      HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) q w cap):
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • coordinateToEuclidean (Q w)
    let W:=hi+3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+hi)
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    let z:ℂ:=(Real.log hi:ℂ)+(φ:ℂ)*I
    let u:=P.first.Ψ z
    (∀w:s.carrier,dist (X w) (X q)≤2*W+4*cap → w∉K) →
      ∃v:s.carrier,X u=X q+hi • d+P.first.u z • m ∧ X v=X q+hi • d+P.secondHeight (hi,φ) • m ∧
        dist (X u) (X v)=|P.first.u z-P.secondHeight (hi,φ)| ∧
        (hi-2*ℓ)/2-4*cap≤dist (Y u) (Y v) ∧
        ∀ρ:ℝ,HasShortPhysicalPath X u v ρ → (hi-2*ℓ)/2-4*cap≤ρ:=by
  intro X Y W
  dsimp only
  intro out
  let lo:=2*ℓ
  have scale:ℓ≤lo:=by dsimp [lo];linarith only [lp]
  have outer:hi<(7/12:ℝ)*L:=by linarith only [rad,room,lp]
  have small:σ≤1/2:=by linarith only [slim]
  have angle:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2):=by constructor <;> linarith only [direction.1,direction.2,Real.pi_pos]
  have hp:0<hi:=by linarith only [lp,span]
  have hw:hi≤W:=by
    dsimp only [W]
    have hh:0≤σ*(2*Real.pi*(n:ℝ)*ℓ+hi):=by positivity
    linarith only [hh,lp]
  have outside(w:s.carrier)(e:dist (X w) (X q)≤W):w∉K:=out w (by linarith only [e,hw,hp,cp])
  let A:=coordinateToEuclidean ∘ P.first.T.symm
  let m:=A ![0,0,1]
  let d:=A ![Real.cos φ,Real.sin φ,0]
  let w:=fun r:ℝ=>(Real.log r:ℂ)+(φ:ℂ)*I
  let p:=P.first.Ψ ∘ w
  let h:=P.first.u ∘ w
  let j:=fun r:ℝ=>P.secondHeight (r,φ)
  let D:=Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
  have fits:=scale.trans_lt (span.trans outer)
  have lpL:0<L:=by linarith only [fits,lp]
  have allIn:Icc lo hi⊆D:=fun r hr=>⟨by linarith only [lp,scale,hr.1],hr.2.trans_lt outer⟩
  obtain ⟨mu,du,orth,v,data⟩:=all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle s normal ap lp fits turns sp.le small P φ angle
  have val (r:ℝ)(hr:r∈D) : X (p r)=X q+r • d+h r • m ∧ X (v r)=X q+r • d+j r • m:=
    ⟨(data r hr).2.2.2.2.1,(data r hr).2.2.2.2.2.1⟩
  have control (r:ℝ)(hr:r∈Icc lo hi):dist (X (p r)) (X q)≤W ∧ dist (X (v r)) (X q)≤W ∧
      dist (X (p r)) (X (v r))=|h r-j r|:=by
    have rd:=allIn hr
    have rp:=lp.trans_le (scale.trans hr.1)
    obtain ⟨hp,hv⟩:=val r rd
    obtain ⟨_,hu,hj⟩:=the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center lp (by linarith only [fits,lpL]) (by omega) sp.le P rd (scale.trans hr.1) angle
    have estimate(k:ℝ)(hk:|k|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r)):
        dist (X q+r • d+k • m) (X q)≤W:=by
      rw [dist_eq_norm,show X q+r • d+k • m-X q=r • d+k • m by abel]
      have triangle:=norm_add_le (r • d) (k • m)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,du,mu,mul_one,mul_one,abs_of_pos rp] at triangle
      dsimp only [W]
      nlinarith only [triangle,hk,hr.2,mul_nonneg sp.le (sub_nonneg.mpr hr.2)]
    refine ⟨hp ▸ estimate _ hu,hv ▸ estimate _ hj,?_⟩
    rw [hp,hv,dist_eq_norm,show X q+r • d+h r • m-(X q+r • d+j r • m)=(h r-j r) • m by rw [sub_smul];abel,norm_smul,mu,mul_one,Real.norm_eq_abs]
  have arc:=the_transverse_flux_of_two_opposite_radial_sheets_is_bounded_by_the_sum_of_their_actual_companion_distances_at_the_two_prescribed_endpoints s normal (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).1⟩) ap (X q) d m mu du orth p v h j (c:=1/2) span
    (fun r hr=>⟨(data r (allIn hr)).1,(data r (allIn hr)).2.1,(data r (allIn hr)).2.2.1,(data r (allIn hr)).2.2.2.1⟩)
    (fun r hr=>⟨outside _ (control r hr).1,outside _ (control r hr).2.1⟩)
    (fun r hr=>Filter.Eventually.mono (isOpen_Ioo.mem_nhds (allIn hr):∀ᶠ t in 𝓝 r,t∈D) (fun t ht=>val t ht))
    (fun r hr=>(data r (allIn hr)).2.2.2.2.2.2.2)
    (fun r hr=>(data r (allIn (Ioo_subset_Icc_self hr))).2.2.2.2.2.2.1)
  have base:lo∈Icc lo hi:=left_mem_Icc.mpr span.le
  have last:hi∈Icc lo hi:=right_mem_Icc.mpr span.le
  obtain ⟨wi,_,second,_,γ,k,eq,lip,_,_⟩:=the_specified_primary_and_interleaved_sheet_points_on_one_inner_ray_are_joined_through_their_own_core_by_a_short_true_equator_crossing_path s normal ap lp room turns sp slim angular P direction cp capture
  have inj:Injective X:=(Homeomorph.smulOfNeZero a ap.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have same:wi=v lo:=inj (second.trans (val lo (allIn base)).2.symm)
  have path:HasShortPhysicalPath X (p lo) (v lo) (4*cap):=same ▸ ⟨γ,k,eq.le,lip⟩
  have gap:=actual_short_physical_path_controls_original_end_companion s K Q (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) a path (by
    intro w near
    apply out
    exact (dist_triangle _ (X (p lo)) _).trans (by linarith only [near,(control lo base).1,hw,hp]))
  change dist (Y (v lo)) (Y (p lo))≤4*cap at gap
  rw [dist_comm] at gap
  change (1/2:ℝ)*(hi-lo)≤dist (Y (p hi)) (Y (v hi))+dist (Y (p lo)) (Y (v lo)) at arc
  have lower:(hi-2*ℓ)/2-4*cap≤dist (Y (p hi)) (Y (v hi)):=by dsimp only [lo] at arc;linarith only [arc,gap]
  refine ⟨v hi,(val hi (allIn last)).1,(val hi (allIn last)).2,(control hi last).2.2,lower,?_⟩
  intro ρ connect
  by_cases smallρ:ρ≤W
  · have long:=actual_short_physical_path_controls_original_end_companion s K Q (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) a connect (by
      intro w near
      change dist (X w) (X (p hi))≤ρ at near
      apply out
      exact (dist_triangle _ (X (p hi)) _).trans (by linarith only [near,(control hi last).1,smallρ,cp]))
    change dist (Y (v hi)) (Y (p hi))≤ρ at long
    rw [dist_comm] at long
    exact lower.trans long
  · linarith only [smallρ,hw,lp,hp,cp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_outer_radius_of_one_captured_opposite_spiral_pair_has_a_linear_companion_gap_and_forces_every_outer_material_return_to_be_long
