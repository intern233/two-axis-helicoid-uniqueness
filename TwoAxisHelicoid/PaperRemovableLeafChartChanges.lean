import TwoAxisHelicoid.PaperRemovableLeafCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology InnerProductSpace Metric
open scoped Topology ContDiff

namespace RemovableLeafChart
variable {D S : Set E3}

def point (P : RemovableLeafChart D S) (w : ℂ) : RemovableLeafPoint D S := by
  classical
  exact if hw : w∈P.domain then P.onDisk w hw else P.onDisk P.center P.center_mem

theorem point_position (P : RemovableLeafChart D S) {w : ℂ} (hw:w∈P.domain) :
    (P.point w).position=coordinateToEuclidean (P.X w) := by simp [point,hw,onDisk]

def toPartialEquiv (P : RemovableLeafChart D S) : PartialEquiv (RemovableLeafPoint D S) ℂ where
  toFun p := P.inv (WithLp.ofLp p.position)
  invFun := P.point
  source := {p | ∃ w∈P.domain,coordinateToEuclidean (P.X w)=p.position}
  target := P.domain
  map_source' := by
    rintro p ⟨w,hw,eq⟩
    rw [←eq]
    change P.inv (P.X w) ∈ P.domain
    rwa [P.left_inv w hw]
  map_target' := fun w hw => ⟨w,hw,(P.point_position hw).symm⟩
  left_inv' := by
    rintro p ⟨w,hw,eq⟩
    apply RemovableLeafPoint.ext
    rw [←eq]
    change (P.point (P.inv (P.X w))).position=_
    rw [P.left_inv w hw,P.point_position hw]
  right_inv' := by
    intro w hw
    rw [P.point_position hw]
    exact P.left_inv w hw

theorem change_mem_iff (P Q : RemovableLeafChart D S) (z:ℂ) :
    z∈(P.toPartialEquiv.symm.trans Q.toPartialEquiv).source ↔
      z∈P.domain ∧ P.X z∈Q.X '' Q.domain := by
  change (z∈P.domain ∧ (∃ w∈Q.domain, coordinateToEuclidean (Q.X w)=(P.point z).position)) ↔ _
  constructor
  · rintro ⟨hz,w,hw,eq⟩
    exact ⟨hz,w,hw,surfaceCartesianEquiv.symm.injective (eq.trans (P.point_position hz))⟩
  · rintro ⟨hz,w,hw,eq⟩
    exact ⟨hz,w,hw,(congrArg coordinateToEuclidean eq).trans (P.point_position hz).symm⟩

theorem change_continuousOn (P Q : RemovableLeafChart D S) :
    ContinuousOn (P.toPartialEquiv.symm.trans Q.toPartialEquiv)
      (P.toPartialEquiv.symm.trans Q.toPartialEquiv).source := by
  intro z hz
  obtain ⟨hd,w,hw,eq⟩ := (P.change_mem_iff Q z).mp hz
  have cont : ContinuousAt (Q.inv ∘ P.X) z := (eq ▸ Q.inv_continuous w hw).comp (P.analyticAt hd).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply cont.congr_of_eventuallyEq
  filter_upwards [P.isOpen_domain.mem_nhds hd] with b hb
  change Q.inv (WithLp.ofLp (P.point b).position)=Q.inv (P.X b)
  rw [P.point_position hb]
  rfl

/-- On the raw blowdown the domain of every filled-disk change of
coordinates is open, including overlaps centered at a singular point. -/
theorem raw_change_open_source
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S) (P Q:RemovableLeafChart (A.leaf x) S) :
    IsOpen (P.toPartialEquiv.symm.trans Q.toPartialEquiv).source := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hd,w,hw,eq⟩ := (P.change_mem_iff Q z).mp hz
  have reg {Z:RemovableLeafChart (A.leaf x) S} {b:ℂ} (hb:b∈Z.domain) :
      ∀ᶠ y in 𝓝 b,(∀ j,HarmonicAt (fun t=>Z.X t j) y) ∧ ConformalCoordinateDerivatives Z.X y := by
    filter_upwards [Z.isOpen_domain.mem_nhds hb] with y hy
    exact ⟨(Z.regular y hy).1,(Z.regular y hy).2.1⟩
  obtain ⟨_,inside,_⟩ := raw_punctured_harmonic_minimal_disks_have_unique_germ finer A regular xr xr
    P.X Q.X rfl (congrArg coordinateToEuclidean eq) (reg hd) (reg hw)
    (P.regular z hd).2.2 (Q.regular w hw).2.2 (P.punctured_at hd) (Q.punctured_at hw)
  filter_upwards [P.isOpen_domain.mem_nhds hd,inside _ (Q.isOpen_domain.mem_nhds hw)] with b hb hQ
  exact (P.change_mem_iff Q b).mpr ⟨hb,hQ⟩
end RemovableLeafChart
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RemovableLeafChart.raw_change_open_source
