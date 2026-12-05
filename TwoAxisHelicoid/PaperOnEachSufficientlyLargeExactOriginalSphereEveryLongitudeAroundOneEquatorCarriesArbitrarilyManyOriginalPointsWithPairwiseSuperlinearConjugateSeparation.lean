import TwoAxisHelicoid.PaperABoundedWindowOfApproximateOrderedScalarDifferencesForcesManyMutuallySeparatedOriginalMaterialLabels
import TwoAxisHelicoid.PaperEverySufficientlyLargeExactPhysicalSphereOfAQuadraticallyControlledUnmarkedOriginalSurfaceRealizesAllBoundedCompanionDifferencesAtEveryPrescribedPairOfEquatorialLongitudes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On each sufficiently large exact sphere, every longitude of one
equatorial band contains a prescribed number of original points. Their
pairwise scalar companion gaps exceed any prescribed multiple of the
physical sphere radius. -/
theorem every_sufficiently_large_exact_original_sphere_under_quadratic_curvature_decay_has_arbitrarily_many_pairwise_companion_separated_actual_points_at_each_longitude_of_one_equatorial_band
    (s:PaperSurface){C R₀:ℝ}(positive:0<C)
    (cap:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (k:ℕ)(T ε:ℝ)(tp:0<T)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∀ᶠ r:ℝ in atTop,∃n:E3,‖n‖=1 ∧ ∀x∈sphere (0:E3) 1,inner ℝ x n=0 →
      ∃s₀:Finset s.carrier,s₀.card=k ∧
        (∀p∈s₀,‖X p‖=r ∧ ∃w b:ℝ,0<w ∧ |w-1|<ε ∧ |b|<ε ∧ r⁻¹ • X p=w • x+b • n) ∧
        ∀p∈s₀,∀q∈s₀,p≠q → T*r< |inner ℝ (V p-V q) n|:=by
  intro X V
  let h:ℝ:=(k*k+1:ℕ)*(10*T)
  let δ:=min ε (T/2)
  have dp:0<δ:=lt_min ep (half_pos tp)
  have data:=on_each_sufficiently_large_exact_physical_sphere_of_a_quadratically_controlled_unmarked_original_surface_all_bounded_companion_differences_are_approximated_at_every_ordered_pair_of_exact_equatorial_longitudes s positive cap K Y R ck rc ru ro companion h δ dp
  filter_upwards [data,eventually_gt_atTop (0:ℝ)] with r rows rp
  obtain ⟨n,nu,curves⟩:=rows
  refine ⟨n,nu,?_⟩
  intro x xu xn
  let A:Set s.carrier:={p|‖X p‖=r ∧ ∃w b:ℝ,0<w ∧ |w-1|<ε ∧ |b|<ε ∧ r⁻¹ • X p=w • x+b • n}
  let f:=fun p:s.carrier=>inner ℝ (r⁻¹ • V p) n
  have sam(j:Fin (k*k+1)):∃p∈A,∃q∈A,|f p-f q-(j.val:ℝ)*(10*T)|<T:=by
    let t:ℝ:=(j.val:ℝ)*(10*T)
    have small:(j.val:ℝ)≤(k*k+1:ℕ):=by exact_mod_cast j.isLt.le
    have top:t≤h:=mul_le_mul_of_nonneg_right small (by positivity)
    have low:0≤t:=by dsimp only [t];positivity
    obtain ⟨p,q,U,b,W,c,pr,qr,up,wp,uh,wh,ix,iz,bh,ch,split⟩:=curves x xu xn x xu xn t ⟨by linarith,top⟩
    refine ⟨p,⟨pr,U,b,up,uh.trans_le (min_le_left _ _),bh.trans_le (min_le_left _ _),ix⟩,
      q,⟨qr,W,c,wp,wh.trans_le (min_le_left _ _),ch.trans_le (min_le_left _ _),iz⟩,?_⟩
    change dist (inner ℝ (r⁻¹ • V p-r⁻¹ • V q) n) t<δ at split
    rw [Real.dist_eq,inner_sub_left] at split
    exact split.trans ((min_le_right _ _).trans_lt (half_lt_self tp))
  obtain ⟨E,num,live,sep⟩:=a_finite_window_of_approximated_scalar_differences_forces_arbitrarily_many_pairwise_separated_material_labels A f k tp sam
  refine ⟨E,num,live,?_⟩
  intro p hp q hq ne
  have gap:=sep p hp q hq ne
  have scale:f p-f q=r⁻¹*(inner ℝ (V p-V q) n):=by dsimp only [f];rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left];ring
  rw [scale,abs_mul,abs_of_pos (inv_pos.mpr rp)] at gap
  simpa only [mul_comm,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] using mul_lt_mul_of_pos_left gap rp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_large_exact_original_sphere_under_quadratic_curvature_decay_has_arbitrarily_many_pairwise_companion_separated_actual_points_at_each_longitude_of_one_equatorial_band
