import TwoAxisHelicoid.PaperNoOpenSpatialWindowAtAnyPointOfANonflatPointedGeodesicPlaneCanLoseAllCurvatureOfTheOriginalMaterial
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Across a fixed window of affine heights, all directions have actual curvature
cores in a uniformly bounded spatial ball and with curvature bounded below in
the same normalized units as the initial blow-up. -/
theorem CenteredOriginalPlaneCharts.comparable_original_curvature_points_in_every_oriented_slab
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(pr:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0 < inner ℝ (F u) n)
    (H:ℝ){ε:ℝ}(ep:0<ε):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    ∃K:ℕ,∀ᶠ i in (l:Filter ℕ),∀n:E3,‖n‖=1→∃w:s.carrier,‖Z i w‖<(K:ℝ) ∧
      1<((K:ℝ)+1)*surfaceCurvatureScale (fun t=>b i • s.position t) w ∧ |inner ℝ (Z i w) n-H|<ε:=by
  intro Y Z
  classical
  let S:=sphere (0:E3) 1
  choose u heights using fun n:S=>(A.surjective_heights_and_uniform_directional_excursions pr base side).1 n (mem_sphere_zero_iff_norm.mp n.property) H
  choose η pos hits using fun n:S=>A.actual_positive_curvature_in_every_spatial_window bp pr base side (u n) (half_pos ep)
  let U:=fun n:S=>{m:E3| |inner ℝ (F (u n)) m-H|<ε/2}
  have op(n:S):IsOpen (U n):=isOpen_lt (((continuous_const.inner continuous_id).sub continuous_const).abs) continuous_const
  have covers:S⊆⋃n:S,U n:=by
    intro n hn
    refine mem_iUnion.mpr ⟨⟨n,hn⟩,?_⟩
    change |inner ℝ (F (u ⟨n,hn⟩)) n-H|<ε/2
    simpa only [heights ⟨n,hn⟩,sub_self,abs_zero] using half_pos ep
  obtain ⟨P,cov⟩:=(isCompact_sphere (0:E3) 1).elim_finite_subcover U op covers
  choose k big using fun n:S=>exists_nat_gt (max (‖F (u n)‖+ε) (1/η n))
  let K:=P.sup k
  refine ⟨K,?_⟩
  filter_upwards [(eventually_all_finset P).mpr (fun n _=>hits n)] with i good
  intro m un
  obtain ⟨n,ip,ang⟩:=mem_iUnion₂.mp (cov (mem_sphere_zero_iff_norm.mpr un))
  obtain ⟨w,near,cur⟩:=good n ip
  change dist (Z i w) (F (u n))<ε/2 at near
  change |inner ℝ (F (u n)) m-H|<ε/2 at ang
  have kK:(k n:ℝ)≤(K:ℝ):=by exact_mod_cast (show k n≤K from Finset.le_sup ip)
  have sK:‖F (u n)‖+ε < (K:ℝ):=((le_max_left _ _).trans_lt (big n)).trans_le kK
  have inv:1/η n < (K:ℝ):=((le_max_right _ _).trans_lt (big n)).trans_le kK
  refine ⟨w,?_,?_,?_⟩
  · linarith [norm_le_norm_add_norm_sub (F (u n)) (Z i w),show ‖F (u n)-Z i w‖<ε/2 by rw [←dist_eq_norm,dist_comm];exact near]
  · have a:= (div_lt_iff₀ (pos n)).mp inv
    have mult:=mul_le_mul_of_nonneg_left cur (show 0≤(K:ℝ)+1 by positivity)
    nlinarith [pos n]
  · have dif:|inner ℝ (Z i w) m-inner ℝ (F (u n)) m|<ε/2:=by
      rw [←inner_sub_left];apply (abs_real_inner_le_norm _ _).trans_lt
      simpa only [un,mul_one,←dist_eq_norm] using near
    exact (abs_sub_le _ (inner ℝ (F (u n)) m) _).trans_lt (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.comparable_original_curvature_points_in_every_oriented_slab
