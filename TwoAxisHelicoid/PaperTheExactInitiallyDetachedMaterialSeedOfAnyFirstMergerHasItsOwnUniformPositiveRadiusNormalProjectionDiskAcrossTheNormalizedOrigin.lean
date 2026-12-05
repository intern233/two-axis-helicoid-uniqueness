import TwoAxisHelicoid.PaperIndependentPhysicalScaleForDeepDetachedMaterialGraphs
import TwoAxisHelicoid.PaperCoreOrNormalizedFirstMergerAcrossTheExactUnitSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- The chosen first-merger point gives a true material chart across its normalized limit at the origin on a fixed positive radius. The chart stays in that point's own subcritical component and is centered at that same point. -/
theorem the_same_initially_detached_seed_of_every_first_merger_has_a_uniform_genuine_normal_projection_disk_across_the_normalized_origin
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N) :
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    ∃T C:ℝ,0<T ∧ 0<C ∧ ∀ᶠ i:ℕ in atTop,
      let p:=D.point i
      let m:=N (X p)
      ∃f:E3→s.carrier,f 0=p ∧ ContinuousOn f (ball 0 T) ∧
        ∀u∈ball 0 T,inner ℝ u m=0 →
          f u∈connectedComponentIn ((Y i) ⁻¹' ball 0 1) p ∧
          dist (Y i (f u)) (Y i p+u)≤16*C*‖u‖^2 ∧
          ‖N (X (f u))-m‖≤4*C*‖u‖ ∧
          fixedNormalProjection m (Y i (f u)-Y i p)=u := by
  intro X Y
  obtain ⟨e,C,ep,cp,all⟩:=detached_material_graph_in_arbitrary_physical_scale
  obtain ⟨B,bp,rows⟩:=all s core normal
  let T:=min (e/16) (1/(32*C))
  have tp : 0<T:=lt_min (by positivity) (by positivity)
  have te : T≤e/16 := min_le_left _ _
  have tc : T*(32*C)≤1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨T,C,tp,cp,?_⟩
  filter_upwards [D.shrinks.eventually_lt_const (one_div_pos.mpr bp),D.collapsed.norm.eventually_lt_const (show ‖(0:E3)‖<e/2 by rw [norm_zero];positivity)] with i small cent
  let p:=D.point i
  have ap:=D.positive i
  have big : B≤1/(a i) := (le_div_iff₀ ap).mpr (by have h:=(lt_div_iff₀ bp).mp small;linarith only [mul_comm (a i) B,h])
  have eq : a i*(1/a i)=1 := by field_simp [ap.ne']
  have balls : X ⁻¹' ball 0 (1/a i)=(Y i) ⁻¹' ball 0 1 := by
    ext q
    change dist (X q) 0<1/a i ↔ dist (a i • X q) 0<1
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg ap.le,lt_div_iff₀ ap,mul_comm]
  have miss : p∉connectedComponentIn (X ⁻¹' ball 0 (1/a i)) core := by rw [balls];exact fun h=>(lt_irrefl 1) ((D.exactOpen i 1).mp h)
  have room : ‖Y i p‖+4*T<e*(a i*(1/a i)) := by rw [eq,mul_one];change ‖Y i p‖<e/2 at cent;linarith only [cent,te,ep]
  have smallTilt : 4*C*T/(a i*(1/a i))≤1/4 := by rw [eq,div_one];nlinarith only [tc]
  obtain ⟨f,f0,fc,fg⟩:=rows (a i) (1/a i) T p ap big tp miss room smallTilt
  refine ⟨f,f0,fc,?_⟩
  intro u hu uperp
  have h:=fg u hu uperp
  refine ⟨balls ▸ h.1,?_⟩
  simpa only [eq,div_one] using h.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_initially_detached_seed_of_every_first_merger_has_a_uniform_genuine_normal_projection_disk_across_the_normalized_origin
