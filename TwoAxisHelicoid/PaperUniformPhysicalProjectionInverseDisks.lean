import TwoAxisHelicoid.PaperPhysicalProjectionRaySections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- A local section of the physical projection with bounded ambient speed. -/
structure PhysicalProjectionInverseDisk {M E F:Type*} [TopologicalSpace M] [MetricSpace E] [MetricSpace F]
    (G:M→E) (X:M→F) (U:Set M) (C:ℝ) (p:M) (r:ℝ) where
  sectionMap:E→M
  center:sectionMap (G p)=p
  continuous:ContinuousOn sectionMap (ball (G p) r)
  inside:∀z∈ball (G p) r,sectionMap z∈U
  rightInverse:∀z∈ball (G p) r,G (sectionMap z)=z
  speed:∀y∈ball (G p) r,∀z∈ball (G p) r,dist (X (sectionMap y)) (X (sectionMap z))≤C*dist y z

variable {M E F:Type*} [TopologicalSpace M] [MetricSpace E] [MetricSpace F]
    {G:M→E} {X:M→F} {U:Set M} {C:ℝ} {p:M} {r:ℝ}

def PhysicalProjectionInverseDisk.restrict (D:PhysicalProjectionInverseDisk G X U C p r) {d:ℝ} (dr:d≤r):
    PhysicalProjectionInverseDisk G X U C p d where
  sectionMap:=D.sectionMap
  center:=D.center
  continuous:=D.continuous.mono (ball_subset_ball dr)
  inside:=fun _ h=>D.inside _ (ball_subset_ball dr h)
  rightInverse:=fun _ h=>D.rightInverse _ (ball_subset_ball dr h)
  speed:=fun _ a _ b=>D.speed _ (ball_subset_ball dr a) _ (ball_subset_ball dr b)

theorem PhysicalProjectionInverseDisk.around_nearby (cont:Continuous G) (D:PhysicalProjectionInverseDisk G X U C p r)
    (pos:0<r) (same:∀ᶠ q in 𝓝 p,D.sectionMap (G q)=q):
    ∀ᶠ q in 𝓝 p,Nonempty (PhysicalProjectionInverseDisk G X U C q (r/2)):=by
  filter_upwards [same,(cont.tendsto p) (ball_mem_nhds (G p) (half_pos pos))] with q eq near
  have sub:ball (G q) (r/2)⊆ball (G p) r:=by intro z hz;exact mem_ball.mpr (by linarith only [dist_triangle z (G q) (G p),mem_ball.mp near,mem_ball.mp hz])
  exact ⟨⟨D.sectionMap,eq,D.continuous.mono sub,fun _ h=>D.inside _ (sub h),
    fun _ h=>D.rightInverse _ (sub h),fun _ h _ h'=>D.speed _ (sub h) _ (sub h')⟩⟩

/-- Uniform steps on a compact set follow from genuine local inverse charts,
without assuming prior path lifting or a covering transformation. -/
theorem compact_uniform_physical_projection_inverse_disks (cont:Continuous G) {K:Set M} (kc:IsCompact K)
    (localDisks:∀p∈K,∃r>0,∃D:PhysicalProjectionInverseDisk G X U C p r,∀ᶠ q in 𝓝 p,D.sectionMap (G q)=q):
    ∃r>0,∀p∈K,Nonempty (PhysicalProjectionInverseDisk G X U C p r):=by
  let P:=fun V:Set M=>∃r>0,∀p∈V,Nonempty (PhysicalProjectionInverseDisk G X U C p r)
  apply kc.induction_on (p:=P)
  · exact ⟨1,zero_lt_one,fun _ h=>False.elim h⟩
  · intro s t sub ht
    obtain ⟨r,pr,all⟩:=ht
    exact ⟨r,pr,fun p h=>all p (sub h)⟩
  · rintro s t ⟨a,ap,as⟩ ⟨b,bp,bs⟩
    refine ⟨min a b,lt_min ap bp,?_⟩
    rintro q (h|h)
    · exact (as q h).map (fun D=>D.restrict (min_le_left _ _))
    · exact (bs q h).map (fun D=>D.restrict (min_le_right _ _))
  · intro q hq
    obtain ⟨r,rp,D,eq⟩:=localDisks q hq
    let V:={y:M|Nonempty (PhysicalProjectionInverseDisk G X U C y (r/2))}
    have near:V∈𝓝 q:=D.around_nearby cont rp eq
    exact ⟨V,mem_nhdsWithin_of_mem_nhds near,r/2,half_pos rp,fun _ h=>h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_uniform_physical_projection_inverse_disks
