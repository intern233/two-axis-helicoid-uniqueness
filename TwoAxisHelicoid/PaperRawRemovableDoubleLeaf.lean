import TwoAxisHelicoid.PaperRawCanonicalSingularGerm
import TwoAxisHelicoid.TwoAxisSingularConicalWedge
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold Matrix RealInnerProductSpace

theorem punctured_minimal_disk_of_rotated_graph {D : Set E3} {o:E3} {r:ℝ} (rp:0<r)
    (T:(Fin 3→ℝ) ≃L[ℝ] (Fin 3→ℝ)) (orth:∀ b c,T b ⬝ᵥ T c=b ⬝ᵥ c)
    (u:ℂ→ℝ) (u0:u 0=0) (sm:∀ z∈ball 0 r,ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z)
    (maps:∀ z∈ball (0:ℂ) r \ {0},o+coordinateToEuclidean (T.symm ![z.re,z.im,u z])∈D) :
    HasPuncturedMinimalDiskAt D o := by
  let Z := T.symm ∘ euclideanGraph u
  let X := fun z => Z z + WithLp.ofLp o
  have pos (z:ℂ) : coordinateToEuclidean (X z) =
      o+coordinateToEuclidean (T.symm ![z.re,z.im,u z]) := by
    change coordinateToEuclidean (T.symm (euclideanGraph u z)+ WithLp.ofLp o)=_
    rw [map_add,add_comm]
    rfl
  have c0 : coordinateToEuclidean (X 0)=o := by
    rw [pos]; simp [u0]
  have smooth := (sm 0 (mem_ball_self rp)).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have gd := euclideanGraph_contDiffAt smooth
  have zd := T.symm.contDiff.contDiffAt.comp (0:ℂ) gd
  have dx : HasFDerivAt X (T.symm.toContinuousLinearMap.comp (fderiv ℝ (euclideanGraph u) 0)) 0 :=
    (T.symm.hasFDerivAt.comp (0:ℂ) (gd.differentiableAt two_ne_zero).hasFDerivAt).add_const _
  refine ⟨X,c0,zd.add contDiffAt_const,?_,?_,?_⟩
  · rw [dx.fderiv]
    exact T.symm.injective.comp (euclideanGraph_immersion (smooth.differentiableAt two_ne_zero))
  · filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    have minG := (euclideanGraph_zero_mean_curvature_iff ((sm z hz).1.of_le (by norm_num))).mpr (sm z hz).2
    have minZ : coordinateMeanCurvature Z z=0 := coordinate_minimal_linear_similarity T.symm
      (k:=1) (fun b c => by simpa using (orth (T.symm b) (T.symm c)).symm) minG
    simpa only [X,one_smul,sub_neg_eq_add] using
      coordinate_minimal_dilation_translation (a:=(1:ℝ)) one_ne_zero (-WithLp.ofLp o) minZ
  · filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz ne
    rw [pos]
    exact maps z ⟨hz,ne⟩

/-- The leaf of every smooth disk extension at a nonzero singularity has two actual normal sheets throughout. -/
theorem raw_removable_leaf_double_throughout
    (s : PaperSurface) {N : s.carrier→E3} (hc:Continuous N) (hn:∀ q,‖N q‖=1)
    (hp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {o : E3} (so : o ∈ S) (nz : o ≠ 0)
    {x:E3} (xr:x∈L \ S) (disk:HasPuncturedMinimalDiskAt (A.leaf x) o) :
    ∀ y∈A.leaf x,HasDoubleNormalSheets s N a l S L y := by
  obtain ⟨r,T,u,y,_,rp,_,_,orth,u0,sm,yr,maps,double,_⟩ :=
    singular_set_avoids_conical_wedge paper_unconditional_one_sided_disk_estimate s hc hn hp a shrinks finer A
      blowup regular hits outside so nz
  have other := punctured_minimal_disk_of_rotated_graph rp T orth u u0 sm maps
  exact (A.unique_leaf_of_punctured_minimal_disks so xr yr disk other).symm ▸ double
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_removable_leaf_double_throughout
