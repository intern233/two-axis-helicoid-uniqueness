import TwoAxisHelicoid.PaperPlanarDiskFamilyRescaling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
def centralHeightPlaneBase (n z:E3):E3:=z-inner ℝ z n • n

theorem centralHeightPlaneBase_zero_height {n:E3} (unit:‖n‖=1) (z:E3):inner ℝ (centralHeightPlaneBase n z) n=0:=by
  simp only [centralHeightPlaneBase,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]

theorem centralHeightPlaneBase_distance {n:E3} (unit:‖n‖=1) (z:E3):
    dist z (centralHeightPlaneBase n z)=|inner ℝ z n|:=by
  rw [dist_eq_norm,centralHeightPlaneBase,sub_sub_cancel,norm_smul,unit,mul_one,Real.norm_eq_abs]

/-- For each prescribed equatorial position, the second scaling carries material disks
of fixed radius on the same original indices, without imposing any rate of convergence. -/
theorem BlowdownRegularAtlas.secondary_material_disks_for_equatorial_position
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    {N:s.carrier→E3} (nc:Continuous N) (uN:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (finer:(l:Filter ℕ)≤atTop) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {n:E3} (unit:‖n‖=1)
    (planes:∀y:E3,inner ℝ y n=0→y∉P→A.leaf y={z:E3|inner ℝ z n=0}\P)
    (mult:∀y:E3,inner ℝ y n=0→y∉P→A.HasUnboundedNormalFiber y)
    (k:ℕ) (z:E3):
    ∀ᶠ j in (l:Filter ℕ), ‖z‖/2<‖centralHeightPlaneBase n z‖ → 0<‖z‖ →
      Nonempty (PhysicalPlanarDiskFamily (fun q=> (a j/‖z‖) • coordinateToEuclidean (s.position q))
        (‖z‖⁻¹ • centralHeightPlaneBase n z) unit (1/4) ‖z‖⁻¹ (k+2)):=by
  by_cases good:‖z‖/2<‖centralHeightPlaneBase n z‖ ∧ 0<‖z‖
  · let y:=centralHeightPlaneBase n z
    have hy:inner ℝ y n=0:=centralHeightPlaneBase_zero_height unit z
    have yn:y∉P:=by
      intro ys
      have eq:y=0:=iso ys
      have lo:=good.1
      change ‖z‖/2<‖y‖ at lo
      rw [eq,norm_zero] at lo;linarith only [lo,good.2]
    have emb:=mult y hy yn
    have plane:=planes y hy yn
    have flat(v:E3)(vp:v∈A.leaf y):inner ℝ v n=inner ℝ y n:=((Set.ext_iff.mp plane v).mp vp).1.trans hy.symm
    have domain(w:ℂ)(hw:w∈ball (0:ℂ) (‖z‖/3)):y+concentrationPlaneInclusion unit w∈A.leaf y:=by
      apply (Set.ext_iff.mp plane _).mpr
      have zero:inner ℝ (concentrationPlaneInclusion unit w) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates unit) w).property
      refine ⟨by change inner ℝ (_+_) n=0;rw [inner_add_left,zero,add_zero,hy],?_⟩
      intro inP
      have eq:y+concentrationPlaneInclusion unit w=0:=iso inP
      have eq':y= -(concentrationPlaneInclusion unit w):=eq_neg_of_add_eq_zero_left eq
      have bound:‖y‖=‖w‖:=by rw [eq',norm_neg,(concentrationPlaneProjection_properties unit).2.2.2]
      have lo:=good.1
      change ‖z‖/2<‖y‖ at lo
      linarith only [lo,bound,mem_ball_zero_iff.mp hw,good.2]
    have raw:=A.unbounded_fiber_gives_actual_ordered_euclidean_disks nc uN orth finer regular hits outside emb.choose unit flat emb (‖z‖/4)
      (by linarith only [good.2]) (‖z‖/3) (by linarith only [good.2]) domain 1 (by norm_num) (k+2)
    filter_upwards [raw] with j disks
    intro _ _
    obtain ⟨u,f,cont,data⟩:=disks
    obtain ⟨F⟩:=physical_planar_disk_family_of_actual_graphs (A.positive j) unit u f cont data
    simpa only [smul_smul,div_eq_inv_mul,mul_one] using PhysicalPlanarDiskFamily.large_center_normalization ‖z‖ good.2 F
  · exact Eventually.of_forall (fun _ g p=>False.elim (good ⟨g,p⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.secondary_material_disks_for_equatorial_position
