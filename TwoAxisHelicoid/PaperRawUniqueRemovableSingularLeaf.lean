import TwoAxisHelicoid.PaperSingularPointMinimalLeafUniqueness
import TwoAxisHelicoid.RegularMinimalIsothermal
import TwoAxisHelicoid.TwoAxisSingularSmoothLeaf
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold Matrix

/-- A smooth immersed minimal disk passes through the specified spatial
point and lies in the specified leaf away from its center. -/
def HasPuncturedMinimalDiskAt (D : Set E3) (o : E3) : Prop :=
  ∃ X : ℂ → Fin 3 → ℝ, coordinateToEuclidean (X 0)=o ∧ ContDiffAt ℝ 2 X 0 ∧
    Injective (fderiv ℝ X 0) ∧ (∀ᶠ z in 𝓝 (0:ℂ), coordinateMeanCurvature X z=0) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → coordinateToEuclidean (X z) ∈ D

theorem HasPuncturedMinimalDiskAt.harmonic_chart {D : Set E3} {o : E3} (hd : HasPuncturedMinimalDiskAt D o) :
    ∃ (Y : ℂ → Fin 3 → ℝ) (v : ℂ), coordinateToEuclidean (Y v)=o ∧
      (∀ᶠ z in 𝓝 v, (∀ j,HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z) ∧
      Injective (fderiv ℝ Y v) ∧ ∀ᶠ z in 𝓝 v,z ≠ v → coordinateToEuclidean (Y z) ∈ D := by
  obtain ⟨X,center,sm,reg,minimal,inside⟩ := hd
  obtain ⟨k,ks,_,_,metric,harmonic,_⟩ := regular_minimal_chart_actual_complex_data sm reg minimal
  let Y := X ∘ k.symm
  have data : ∀ᶠ w in 𝓝 (k 0),
      ((∀ j,HarmonicAt (fun u => Y u j) w) ∧ ConformalCoordinateDerivatives Y w) ∧
        Injective (fderiv ℝ Y w) := by
    filter_upwards [harmonic.eventually,metric] with w hw hm
    obtain ⟨c,cp,fac⟩ := hm
    obtain ⟨equal,orth,inj⟩ := conformal_immersion_of_metric_factor _ cp fac
    exact ⟨⟨fun j => hw.comp_CLM (ContinuousLinearMap.proj j),
      (conformalCoordinateDerivatives_iff_dot (hw.1.differentiableAt (by norm_num))).mpr
        ⟨equal,orth⟩⟩,inj⟩
  refine ⟨Y,k 0,by simpa only [Y,Function.comp_apply,k.left_inv ks] using center,
    data.mono (fun _ h => h.1),data.self_of_nhds.2,?_⟩
  filter_upwards [(k.tendsto_symm ks).eventually inside,k.open_target.mem_nhds (k.map_source ks)] with z hz zt
  intro ne
  apply hz
  intro eq
  exact ne ((k.right_inv zt).symm.trans (congrArg k eq))

theorem BlowdownRegularAtlas.unique_leaf_of_punctured_minimal_disks
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x y o : E3} (singular : o ∈ S)
    (xr : x ∈ L \ S) (yr : y ∈ L \ S)
    (hx : HasPuncturedMinimalDiskAt (A.leaf x) o) (hy : HasPuncturedMinimalDiskAt (A.leaf y) o) :
    A.leaf x = A.leaf y := by
  obtain ⟨X,u,xc,hx,ix,px⟩ := hx.harmonic_chart
  obtain ⟨Y,v,yc,hy,iy,py⟩ := hy.harmonic_chart
  exact minimal_punctured_disk_germs_through_singular_have_same_leaf A singular xr yr X Y xc yc hx hy ix iy px py

/-- For every nonzero singular point of a genuine raw blowdown, there is a
unique leaf admitting a regular minimal disk through it. -/
theorem raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
    (s : PaperSurface) (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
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
    {o : E3} (so : o ∈ S) (nz : o ≠ 0) :
    ∃! D : Set E3, (∃ x ∈ L \ S, D=A.leaf x) ∧ HasPuncturedMinimalDiskAt D o := by
  obtain ⟨r,T,u,y,_,_,rp,_,orth,_,_,_,u0,sm,_,yr,maps,_⟩ :=
    paper_singular_blowdown_smooth_extended_leaf paper_unconditional_one_sided_disk_estimate
      s a shrinks finer A blowup regular hits outside so nz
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
  have disk : HasPuncturedMinimalDiskAt (A.leaf y) o := by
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
  refine ⟨A.leaf y,⟨⟨y,yr,rfl⟩,disk⟩,?_⟩
  rintro D ⟨⟨x,xr,rfl⟩,other⟩
  exact A.unique_leaf_of_punctured_minimal_disks so xr yr other disk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
