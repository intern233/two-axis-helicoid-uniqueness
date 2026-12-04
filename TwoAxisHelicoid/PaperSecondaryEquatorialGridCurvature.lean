import TwoAxisHelicoid.PaperRawEquatorialWedgeCurvature
import TwoAxisHelicoid.PaperRawBlowdownAxisSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Curvature bounds in the first equatorial wedge can be imposed
on every finite set of equatorial samples in a further dilation. -/
theorem secondary_grid_finite_curvature_witnesses
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} (pos:∀j,0<a j)
    (m:E3) {δ:ℝ}
    (control:∀y:E3,y≠0 → inner ℝ y m=0 →
      ∀ᶠ j in (l:Filter ℕ),∀q:s.carrier,
        dist (a j • coordinateToEuclidean (s.position q)) y<δ*‖y‖ →
        surfaceCurvatureScale (fun t=>a j • s.position t) q≤32/‖y‖)
    (g:ℕ→E3)(gp:∀k,inner ℝ (g k) m=0)(gn:∀k,g k≠0)
    (ρ:ℕ→ℝ)(rp:∀i,0<ρ i)(i:ℕ):
    ∀ᶠ j in (l:Filter ℕ),∀k ≤ i,∀q:s.carrier,
      dist ((a j/ρ i) • coordinateToEuclidean (s.position q)) (g k)<δ*‖g k‖ →
      surfaceCurvatureScale (fun t=>(a j/ρ i) • s.position t) q≤32/‖g k‖:=by
  have each(k:ℕ):∀ᶠ j in (l:Filter ℕ),∀q:s.carrier,
      dist ((a j/ρ i) • coordinateToEuclidean (s.position q)) (g k)<δ*‖g k‖ →
      surfaceCurvatureScale (fun t=>(a j/ρ i) • s.position t) q≤32/‖g k‖:=by
    have height:inner ℝ (ρ i • g k) m=0:=by rw [real_inner_smul_left,gp,mul_zero]
    filter_upwards [control (ρ i • g k) (smul_ne_zero (rp i).ne' (gn k)) height] with j bound
    intro q loc
    have cancel:ρ i • ((a j/ρ i) • coordinateToEuclidean (s.position q))=a j • coordinateToEuclidean (s.position q):=by
      rw [smul_smul,show ρ i*(a j/ρ i)=a j by field_simp [(rp i).ne']]
    have nor:‖ρ i • g k‖=ρ i*‖g k‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rp i)]
    have near:dist (a j • coordinateToEuclidean (s.position q)) (ρ i • g k)<δ*‖ρ i • g k‖:=by
      rw [←cancel,dist_smul₀,Real.norm_eq_abs,abs_of_pos (rp i),nor]
      nlinarith [mul_lt_mul_of_pos_left loc (rp i)]
    have b:=bound q near
    rw [surface_curvature_under_raw_dilation s (pos j),nor,le_div_iff₀ (mul_pos (rp i) (norm_pos_iff.mpr (gn k)))] at b
    rw [surface_curvature_under_raw_dilation s (div_pos (pos j) (rp i)),div_div_eq_mul_div,
      le_div_iff₀ (norm_pos_iff.mpr (gn k))]
    calc
      surfaceCurvatureScale s.position q * ρ i / a j * ‖g k‖
          = surfaceCurvatureScale s.position q / a j * (ρ i * ‖g k‖) := by ring
      _ ≤ 32 := b
  filter_upwards [(Finset.eventually_all (Finset.range (i+1)) (l:=(l:Filter ℕ))).mpr (fun k _=>each k)] with j hj
  exact fun k hk=>hj k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.secondary_grid_finite_curvature_witnesses
