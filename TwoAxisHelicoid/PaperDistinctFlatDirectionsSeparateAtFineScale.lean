import TwoAxisHelicoid.PaperOpenScaleEventsForPlaneNormalSamples
import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
import TwoAxisHelicoid.PaperRawPolarSingularSetOnCoordinateAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Two distinct proposed normal directions cannot be simultaneously
sampled to arbitrarily fine resolution on the same vanishing scale.
The domain here is every original surface, without either an axis or
a finite-modulus collar. -/
theorem mutually_nonparallel_plane_grids_on_original_surface_separate
    (s:PaperSurface) (N:s.carrier→E3) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {I:Type*} [Finite I] (n:I→E3) (nu:∀i,‖n i‖=1)
    (incomp:∀i j,(n i=n j ∨ n i= -(n j))→i=j) (g:I→ℕ→E3)
    (dense:∀i,∀x:E3,inner ℝ x (n i)=0→∀ρ:ℝ,0<ρ→∃k:ℕ,dist (g i k) x<ρ)
    (a:ℕ→ℝ) (pos:∀i,0<a i) (sh:Tendsto a atTop (𝓝 0)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:ℕ,∀i j:I,a m∈planeNormalSampleEvent X N (n i) (g i) m→
      a m∈planeNormalSampleEvent X N (n j) (g j) m→i=j:=by
  intro X
  by_contra! no
  choose i j hi hj neq using no
  obtain ⟨φ,P,L,l,mono,_,_,_,_,finer,blowup,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
  have fsh:=sh.comp mono.tendsto_atTop
  obtain ⟨k,ek⟩:∃k:I,∀ᶠ t in (l:Filter ℕ),i (φ t)=k:=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun t=>⟨i (φ t),rfl⟩)
  obtain ⟨w,ew⟩:∃w:I,∀ᶠ t in (l:Filter ℕ),j (φ t)=w:=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun t=>⟨j (φ t),rfl⟩)
  have neq':k≠w:=by
    obtain ⟨t,ii,jj⟩:=(ek.and ew).exists
    exact ii ▸ jj ▸ neq (φ t)
  have dim:dimH P≤1:=(raw_blowdown_singular_projection_cover s (a ∘ φ) fsh finer A blowup reg hits outside).1
  have flat(v:I)(samples:∀ᶠ t in (l:Filter ℕ),a (φ t)∈planeNormalSampleEvent X N (n v) (g v) (φ t)):
      IsFlatBlowdownPlane A (n v) 0:=by
    obtain ⟨x,height,free⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim (nu v) 0
    apply A.flat_plane_of_original_normal_approximations finer reg hits outside N unit orth (nu v)
      ⟨x,free,(real_inner_comm _ _).trans height⟩
    exact planeNormalSampleEvent_to_full_witnesses X N (n v) (g v) (dense v) (mono.tendsto_atTop.mono_left finer) samples
  have f₁:=flat k (ek.mono fun t eq=>eq ▸ hi (φ t))
  have f₂:=flat w (ew.mono fun t eq=>eq ▸ hj (φ t))
  exact neq' (incomp k w (flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s (a ∘ φ) fsh finer A blowup reg hits outside f₁ f₂))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mutually_nonparallel_plane_grids_on_original_surface_separate
