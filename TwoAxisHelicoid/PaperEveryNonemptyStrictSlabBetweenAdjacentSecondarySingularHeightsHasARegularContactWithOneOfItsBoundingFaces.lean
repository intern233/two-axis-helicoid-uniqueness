import TwoAxisHelicoid.PaperEveryRegularPointOfTheStrictSlabBetweenTwoSecondarySingularPlanesLiesInAnActualCenteredMinimalDiskEntirelyContainedInThatSameStrictMaterialSlab
import TwoAxisHelicoid.PaperASecondaryCurvatureConcentrationAnywhereInTheFrameIsEnoughForTheWholeClassificationOfTruePlanarGermsAtEveryRegularPointRegardlessOfCurvatureAtTheChosenOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- A nonempty contact-free interior would be closed and would attain its
lowest height. The actual immersed disk through its minimizer would then
be flat at a height without a curvature singularity. The punctured
halfspace maximum principle first eliminates potential isolated contacts. -/
theorem every_nonempty_open_slab_between_adjacent_secondary_singular_heights_has_a_regular_spatial_contact_on_one_of_its_two_faces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty →
      ∃v:E3,(v=lo ∨ v=hi) ∧ ∃y:E3,H y=H v ∧ y≠v ∧ y∈closure K := by
  intro o b Y Z S H L here lo low hi high K gap ne
  have reg(x:E3)(xk:x∈K):x∉S:=fun xs=>gap x xs xk.2
  have disks:=fun (x:E3)(xk:x∈K)=>every_regular_point_of_the_strict_material_slab_between_two_secondary_singular_levels_has_a_centered_genuine_harmonic_disk_contained_in_that_open_slab
    D nz wh flat normal p tp tz here lo low hi high x xk (reg x xk)
  have plaques:=a_set_filled_by_genuine_centered_original_limit_disks_has_local_physical_minimal_plaques disks
  have closedL:IsClosed L:=materialSetTrace_closed _ _
  have ch:Continuous H:=continuous_const.inner continuous_id
  have inL:closure K⊆L:=closure_minimal (fun _ v=>v.1) closedL
  have levels:closure K⊆H ⁻¹' Icc (H lo) (H hi):=closure_minimal (fun _ v=>Ioo_subset_Icc_self v.2) (isClosed_Icc.preimage ch)
  have gap_pos:H lo<H hi:=by obtain ⟨x,xm⟩:=ne;exact xm.2.1.trans xm.2.2
  have separated:lo≠hi:=fun eq=>gap_pos.ne (congrArg H eq)
  have R0:=dist_pos.mpr separated
  by_contra missing
  have single(v:E3)(side:v=lo ∨ v=hi)(y:E3)(yc:y∈closure K)(yh:H y=H v):y=v:=by
    by_contra diff
    exact missing ⟨v,side,y,yh,diff,yc⟩
  have boundary(y:E3)(yc:y∈closure K)(outside:y∉K):y=lo ∨ y=hi:=by
    have between:=levels yc
    change H y∈Icc (H lo) (H hi) at between
    by_cases eq:H y=H lo
    · exact Or.inl (single lo (Or.inl rfl) y yc eq)
    right
    apply single hi (Or.inr rfl) y yc
    apply le_antisymm between.2
    exact le_of_not_gt (fun below=>outside ⟨inL yc,lt_of_le_of_ne between.1 (Ne.symm eq),below⟩)
  have strictClosed:IsClosed K:=by
    apply isClosed_of_closure_subset
    intro x xc
    by_contra xk
    rcases boundary x xc xk with lx|hx
    · subst x
      obtain ⟨y,yc,yn,short,off⟩:=plaques.a_strict_supporting_plane_contact_cannot_be_an_isolated_boundary_point
        (n:=n) (p:=lo) flat.1 (fun z zk=>zk.2.1) xc (dist lo hi) R0
      rcases boundary y yc off with eq|eq
      · exact yn eq
      · rw [eq,dist_comm] at short;exact short.false
    · subst x
      have above:∀x∈K,inner ℝ (-n) hi < inner ℝ (-n) x:=by
        intro x xk
        rw [inner_neg_left,inner_neg_left,neg_lt_neg_iff]
        exact xk.2.2
      obtain ⟨y,yc,yn,short,off⟩:=plaques.a_strict_supporting_plane_contact_cannot_be_an_isolated_boundary_point
        (n:= -n) (p:=hi) (by simpa using flat.1) above xc (dist lo hi) R0
      rcases boundary y yc off with eq|eq
      · rw [eq] at short;exact short.false
      · exact yn eq
  obtain ⟨x,xk,minimum⟩:=plaques.a_nonempty_closed_minimal_set_attains_each_affine_height_bounded_from_below
    strictClosed ne flat.1 (H lo) (fun x xk=>xk.2.1.le)
  obtain ⟨Q,atx,into⟩:=disks x xk
  have inside:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have minH:IsLocalMin (fun z=>H (coordinateToEuclidean (Q.position z))) 0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) Q.positive] with z zin
    change H (coordinateToEuclidean (Q.position 0))≤H (coordinateToEuclidean (Q.position z))
    rw [atx]
    exact minimum _ (into z zin)
  have planar:=Q.a_local_height_extremum_gives_an_actual_planar_germ n inside (Or.inl minH)
  change HasCenteredOriginalFlatGerm s p b D.l n (H (coordinateToEuclidean (Q.position 0))) (coordinateToEuclidean (Q.position 0)) at planar
  rw [atx] at planar
  have singular:=((all_flat_germs_in_a_secondary_first_merger_zoom_with_any_actual_concentration_have_the_common_normal_and_occur_exactly_at_its_true_singular_heights
    D nz wh flat normal p tp tz here ⟨lo,low⟩ x (reg x xk)).1 n flat.1 planar).2
  obtain ⟨z,zs,same⟩:=singular
  change H z=H x at same
  exact gap z zs (by rw [same];exact xk.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonempty_open_slab_between_adjacent_secondary_singular_heights_has_a_regular_spatial_contact_on_one_of_its_two_faces
