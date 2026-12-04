import TwoAxisHelicoid.PaperRawCanonicalSingularGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology InnerProductSpace Metric
open scoped Topology ContDiff

/-- The points obtained by adjoining to a regular leaf its smooth
removable singularities. The topology will be supplied by minimal disks. -/
@[ext] structure RemovableLeafPoint (D S : Set E3) where
  position : E3
  lies : position ∈ D ∨ position ∈ S ∧ HasPuncturedMinimalDiskAt D position

/-- A coordinate disk for the filled leaf has an actual harmonic conformal
position map. Away from its center it lies in the original regular leaf. -/
structure RemovableLeafChart (D S : Set E3) where
  X : ℂ → Fin 3 → ℝ
  center : ℂ
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  center_mem : center ∈ domain
  center_lies : coordinateToEuclidean (X center) ∈ D ∨
    coordinateToEuclidean (X center) ∈ S ∧ HasPuncturedMinimalDiskAt D (coordinateToEuclidean (X center))
  regular : ∀ w ∈ domain, (∀ j,HarmonicAt (fun z => X z j) w) ∧ ConformalCoordinateDerivatives X w ∧
    Injective (fderiv ℝ X w)
  punctured : ∀ w ∈ domain,w≠center → coordinateToEuclidean (X w) ∈ D
  inv : (Fin 3 → ℝ) → ℂ
  inv_continuous : ∀ w∈domain, ContinuousAt inv (X w)
  left_inv : ∀ w∈domain,inv (X w)=w

namespace RemovableLeafChart
variable {D S : Set E3}
theorem analyticAt (P : RemovableLeafChart D S) {w : ℂ} (hw : w∈P.domain) :
    AnalyticAt ℝ P.X w := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((P.regular w hw).1 j)

def onDisk (P : RemovableLeafChart D S) (w : ℂ) (hw:w∈P.domain) : RemovableLeafPoint D S :=
  ⟨_,by
    by_cases e:w=P.center
    · exact e ▸ P.center_lies
    · exact Or.inl (P.punctured w hw e)⟩

theorem punctured_at (P : RemovableLeafChart D S) {w : ℂ} (hw : w∈P.domain) :
    ∀ᶠ z in 𝓝 w,z≠w → coordinateToEuclidean (P.X z)∈D := by
  by_cases e:w=P.center
  · subst w
    filter_upwards [P.isOpen_domain.mem_nhds hw] with z hz
    exact P.punctured z hz
  · filter_upwards [P.isOpen_domain.mem_nhds hw,eventually_ne_nhds e] with z hz ne
    exact fun _ => P.punctured z hz ne

theorem exists_at_analytic_chart
    (p : RemovableLeafPoint D S) (X : ℂ → Fin 3 → ℝ) {u : ℂ}
    (center : coordinateToEuclidean (X u)=p.position)
    (hx : ∀ᶠ z in 𝓝 u,(∀ j,HarmonicAt (fun w=>X w j) z) ∧ ConformalCoordinateDerivatives X z)
    (ix : Injective (fderiv ℝ X u))
    (px : ∀ᶠ z in 𝓝 u,z ≠ u → coordinateToEuclidean (X z)∈D) :
    ∃ P : RemovableLeafChart D S,coordinateToEuclidean (P.X P.center)=p.position := by
  have smooth : AnalyticAt ℝ X u := analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)
  obtain ⟨g,U,ou,uin,cg,back⟩ := smooth_local_left_inverse smooth.contDiffAt ix
  have ni : ∀ᶠ z in 𝓝 u,Injective (fderiv ℝ X z) :=
    (smooth.contDiffAt.continuousAt_fderiv (n:=1) one_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ix)
  have cont : ∀ᶠ z in 𝓝 u, ContinuousAt g (X z) := smooth.continuousAt.eventually
    (((cg.of_le (show (1:WithTop ℕ∞)≤∞ by simp)).eventually (by simp)).mono (fun _ h=>h.continuousAt))
  obtain ⟨V,sub,ov,vin⟩ := _root_.mem_nhds_iff.mp ((hx.and ni).and (px.and (cont.and (ou.mem_nhds uin))))
  refine ⟨⟨X,u,V,ov,vin,center ▸ p.lies,?_,?_,g,?_,?_⟩,center⟩
  · exact fun w hw=>⟨(sub hw).1.1.1,(sub hw).1.1.2,(sub hw).1.2⟩
  · exact fun w hw=>(sub hw).2.1
  · exact fun w hw=>(sub hw).2.2.1
  · exact fun w hw=>back w (sub hw).2.2.2
end RemovableLeafChart

/-- Actual regular patches and removable minimal disks together give a
coordinate disk at every point of the filled raw leaf. -/
theorem BlowdownRegularAtlas.removableLeaf_has_chart
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (xr : x∈L \ S)
    (p : RemovableLeafPoint (A.leaf x) S) :
    ∃ P : RemovableLeafChart (A.leaf x) S,coordinateToEuclidean (P.X P.center)=p.position := by
  rcases p.lies with hp|⟨_,disk⟩
  · let P := A.patches p.position (A.leaf_subset_regular xr hp)
    obtain ⟨r,rp,rs,_,inside⟩ := A.leaf_contains_patch_nbhd xr hp P
    have near : ∀ᶠ z in 𝓝 (0:ℂ),z∈ball (0:ℂ) r := ball_mem_nhds _ rp
    have zero : (0:ℂ)∈ball 0 (1/4096:ℝ) := by apply mem_ball_self; norm_num
    apply RemovableLeafChart.exists_at_analytic_chart p P.position P.center _ (P.regular 0 zero)
    · exact near.mono fun z hz _ => (inside z hz).1
    · filter_upwards [near] with w hw
      have h := ball_subset_ball rs hw
      exact ⟨fun j=>(P.harmonic w h).comp_CLM (ContinuousLinearMap.proj j),P.conformal w h⟩
  · obtain ⟨X,u,atp,h,i,l⟩ := disk.harmonic_chart
    exact RemovableLeafChart.exists_at_analytic_chart p X atp h i l
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_has_chart
