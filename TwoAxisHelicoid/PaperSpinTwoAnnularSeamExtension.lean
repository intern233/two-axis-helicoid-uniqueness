import TwoAxisHelicoid.PaperSpinCompareSphereOrientations
import TwoAxisHelicoid.PaperSpinDiskSidePreservingGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_two_compatible_disk_extensions (A B:SpinHoledSphere Bool) (T:Bool→SpinSpherePartialDiffeomorphism)
    (one:∀i,∃F:SpinSphereDiffeomorphism,F '' (A.disk i).disk (A.cut i)=(B.disk i).disk (B.cut i) ∧
       ∀x∈A.circle i,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 x] T i)
    (orient:∃x∈A.circle false,∃y∈A.circle true,
      0<LinearMap.det (mfderiv Rp Rp (T false) x).toLinearMap*LinearMap.det (mfderiv Rp Rp (T true) y).toLinearMap):
    ∃K:SpinSphereDiffeomorphism,(∀i,K '' (A.disk i).disk (A.cut i)=(B.disk i).disk (B.cut i)) ∧
      ∀i,∀x∈A.circle i,(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 x] T i:=by
  obtain ⟨F,fa,fe⟩:=one false
  obtain ⟨G,gb,ge⟩:=one true
  obtain ⟨x,hx,y,hy,sg⟩:=orient
  have ff:(show ℂ→L[ℝ]ℂ from mfderiv Rp Rp F x)=mfderiv Rp Rp (T false) x:=(fe x hx).mfderiv_eq (I:=Rp) (I':=Rp)
  have gg:(show ℂ→L[ℝ]ℂ from mfderiv Rp Rp G y)=mfderiv Rp Rp (T true) y:=(ge y hy).mfderiv_eq (I:=Rp) (I':=Rp)
  have sign:0<LinearMap.det (mfderiv Rp Rp F x).toLinearMap*LinearMap.det (mfderiv Rp Rp G y).toLinearMap:=by
    change 0<LinearMap.det (show ℂ→L[ℝ]ℂ from mfderiv Rp Rp F x).toLinearMap*LinearMap.det (show ℂ→L[ℝ]ℂ from mfderiv Rp Rp G y).toLinearMap
    rw [ff,gg];exact sg
  let S:=F.trans G.symm
  let U:=((A.disk true).disk (A.cut true))ᶜ
  have sep (C:SpinHoledSphere Bool):Disjoint ((C.disk false).disk (C.cut false)) ((C.disk true).disk (C.cut true)):=by
    apply (C.apart false true (by decide)).mono
    · exact image_mono (closedBall_subset_closedBall (C.margin false).le)
    · exact image_mono (closedBall_subset_closedBall (C.margin true).le)
  have book:(A.disk false).disk (A.cut false)⊆U:=fun _ h=>Set.disjoint_left.mp (sep A) h
  have moves:MapsTo S ((A.disk false).disk (A.cut false)) U:=by
    intro z hz hit
    have ih:F z∈(B.disk false).disk (B.cut false):=fa ▸ mem_image_of_mem F hz
    have jh:G (S z)∈(B.disk true).disk (B.cut true):=gb ▸ mem_image_of_mem G hit
    rw [show G (S z)=F z from G.apply_symm_apply _] at jh
    exact Set.disjoint_left.mp (sep B) ih jh
  obtain ⟨L,le,away⟩:=spin_localize_positive_disk_action (A.disk false) (A.positive false) (A.margin false)
    S (spin_relative_sphere_map_positive F G x y sign _) ((A.disk true).disk_compact (A.margin true).le).isClosed.isOpen_compl
    ((A.disk true).both_sides_connected (A.positive true) (A.margin true)).2 book moves
  let K:=L.trans G
  have atL {p} (h:p∈(A.disk false).disk (A.cut false)):(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] F:=by
    filter_upwards [le p h] with z e
    change G (L z)=F z
    rw [e];exact G.apply_symm_apply _
  have atR {p} (h:p∈(A.disk true).disk (A.cut true)):(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] G:=by
    filter_upwards [away p (fun n=>n h)] with z e
    exact congrArg G e
  refine ⟨K,?_,?_⟩
  · intro i;cases i
    · exact (Set.EqOn.image_eq (fun _ h=>(atL h).self_of_nhds)).trans fa
    · exact (Set.EqOn.image_eq (fun _ h=>(atR h).self_of_nhds)).trans gb
  · intro i p h;cases i
    · exact (atL (image_mono sphere_subset_closedBall h)).trans (fe p h)
    · exact (atR (image_mono sphere_subset_closedBall h)).trans (ge p h)

theorem spin_two_boundary_germs (A B:SpinHoledSphere Bool) (T:Bool→SpinSpherePartialDiffeomorphism)
    (src:∀i,A.circle i⊆(T i).source) (map:∀i,T i '' A.circle i=B.circle i)
    (side:∀i,∃p∈A.circle i,p∈closure (((A.disk i).disk (A.cut i))ᶜ ∩ T i ⁻¹' ((B.disk i).disk (B.cut i))ᶜ))
    (orient:∃x∈A.circle false,∃y∈A.circle true,
      0<LinearMap.det (mfderiv Rp Rp (T false) x).toLinearMap*LinearMap.det (mfderiv Rp Rp (T true) y).toLinearMap):
    ∃K:SpinSphereDiffeomorphism,(∀i,K '' (A.disk i).disk (A.cut i)=(B.disk i).disk (B.cut i)) ∧
      ∀i,∀x∈A.circle i,(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 x] T i:=by
  have one (i:Bool):∃F:SpinSphereDiffeomorphism,F '' (A.disk i).disk (A.cut i)=(B.disk i).disk (B.cut i) ∧
       ∀x∈A.circle i,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 x] T i:=
    spin_seam_disk_extension _ _ (A.positive i) (B.positive i) (A.margin i) (B.margin i) (T i) (src i) (map i) (side i)
  exact spin_two_compatible_disk_extensions A B T one orient

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_two_boundary_germs
