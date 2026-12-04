import TwoAxisHelicoid.PaperCompactBlowdownLiftsAtInfinity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff Manifold
def puncturedSquarePlanePoint (q:SpinPuncturedSquare):ℝ×ℝ:=(q.1.1.1,q.1.2.1)
theorem puncturedSquarePlanePoint_continuous:Continuous puncturedSquarePlanePoint:=by
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
theorem puncturedSquarePlanePoint_injective:Injective puncturedSquarePlanePoint:=by
  intro x y e
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e)))

/-- One fixed pair of real coordinates separates all points of the original
annular end. The compact set is chosen entirely from the given topological torus. -/
theorem PaperSurface.planar_coordinates_outside_compact (s:PaperSurface):
    ∃C:Set s.carrier,IsCompact C ∧ ∃f:C(↥Cᶜ,ℝ×ℝ),Injective f:=by
  let t:=s.topologicalType
  let C:=t ⁻¹' puncturedGeneratorCore s.modelTorus
  have cc:IsCompact C:=t.isProperMap.isCompact_preimage (puncturedGeneratorCore_isCompact _)
  let W: Set (PuncturedPeriodTorus s.modelTorus):=(puncturedGeneratorCore s.modelTorus)ᶜ
  let j:C(↥Cᶜ,↥W):=⟨fun x=>⟨t x.1,x.2⟩,(t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨u,proj⟩:=compact_spine_complement_lifts_to_punctured_square s.modelTorus
  let f:C(↥Cᶜ,ℝ×ℝ):=⟨_,puncturedSquarePlanePoint_continuous.comp (u.continuous.comp j.continuous)⟩
  refine ⟨C,cc,f,?_⟩
  intro x y e
  have eq:u (j x)=u (j y):=puncturedSquarePlanePoint_injective e
  have tq:t x.1=t y.1:=(proj (j x)).symm.trans ((congrArg (puncturedSpinSquareProjection _) eq).trans (proj (j y)))
  exact Subtype.ext (t.injective tq)

theorem compact_lifts_to_plane {s:PaperSurface} {a:ℕ→ℝ} {l:Filter ℕ} (small:Tendsto a l (𝓝 0)) {K:Set E3} (ck:IsCompact K) (off:(0:E3)∉K)
    {U:Set E3} (inc:K⊆U) (π:ℕ→E3→s.carrier) (ct:∀ᶠ j in l,ContinuousOn (π j) U)
    (cv:TendstoUniformlyOn (fun j z=>a j • coordinateToEuclidean (s.position (π j z))) id l K):
    ∀ᶠ j in l,∃e:C(K,ℝ×ℝ),∀x y:K,e x=e y ↔ π j x=π j y:=by
  obtain ⟨C,cc,f,inj⟩:=s.planar_coordinates_outside_compact
  have smooth:Continuous (fun p=>coordinateToEuclidean (s.position p)):=coordinateToEuclidean.continuous.comp s.smooth.continuous
  filter_upwards [compact_lifts_avoid_every_original_core ck off _ smooth a small π cv C cc,ct] with j escape cj
  let q:C(K,↥Cᶜ):=⟨fun x=>⟨π j x,escape x x.2⟩,(continuousOn_iff_continuous_domRestrict.mp (cj.mono inc)).subtype_mk _⟩
  refine ⟨f.comp q,?_⟩
  intro x y
  constructor
  · intro eq;exact congrArg Subtype.val (inj eq)
  · intro eq;exact congrArg f (Subtype.ext eq : q x=q y)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.planar_coordinates_outside_compact
#print axioms TwoAxisHelicoid.Paper.compact_lifts_to_plane
