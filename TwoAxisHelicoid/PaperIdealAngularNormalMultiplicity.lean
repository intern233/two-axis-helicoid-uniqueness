import TwoAxisHelicoid.PaperIdealAngleComponentControl
import TwoAxisHelicoid.PaperMarkedNormalFiberForcesConcentration
import TwoAxisHelicoid.PaperConcentrationEqualsInfiniteSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
def MarkedNormalMultiplicity {ι Y:Type*} (l:Filter ι) (Z:ι→Y→E3) (T:Set Y) (x n:E3):Prop:=
  UnboundedHeightMultiplicity l (fun i b=>∃p∈T,Z i p=x+b • n)

theorem marked_normal_multiplicity_sign {ι Y:Type*} (l:Filter ι) (Z:ι→Y→E3)
    (T:Set Y) (x v w:E3) (sign:v=w ∨ v= -w):
    MarkedNormalMultiplicity l Z T x v ↔ MarkedNormalMultiplicity l Z T x w:=by
  have h:=unbounded_normal_fiber_orientation_independent (fun i (q:T)=>Z i q) l x v w sign
  simpa only [MarkedNormalMultiplicity,UnboundedHeightMultiplicity,Set.mem_range,Subtype.exists,exists_prop] using h

def BlowdownRegularAtlas.HasIdealAngularNormalFiber {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (u:ℂ) (T:Set ℂ→Set s.carrier) (x:E3):Prop:=
  ∃hx:x∈L \ P,∀V∈𝓝 u,MarkedNormalMultiplicity (l:Filter ℕ)
    (fun i p=>a i • coordinateToEuclidean (s.position p)) (T V) x (euclideanUnitChartNormal (A.patches x hx).position 0)

theorem BlowdownRegularAtlas.angular_concentration_iff_normal_fiber
    {s:PaperSurface} {N:s.carrier→E3} (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {u:ℂ} {T:Set ℂ→Set s.carrier} {x:E3} (hx:x∈L \ P) (ctrl:PhysicalIdealAngleControl a l x u T):
    (∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)) ↔
      A.HasIdealAngularNormalFiber u T x:=by
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  have angle:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside N unit orth (by norm_num:(0:ℝ)<1/4)
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨V,near,B,rb⟩:=regular x hx.2
  obtain ⟨ρ,rp,transfer⟩:=ctrl
  constructor
  · intro conc
    refine ⟨hx,?_⟩
    intro W nw
    obtain ⟨U,nu,move⟩:=transfer W nw
    have many:=marked_concentration_forces_marked_normal_fiber s A.positive (T U) (T W) (conc U nu) rp move
      ⟨V,near,B,finer rb⟩ N nc unit orth n un angle
    simpa only [MarkedNormalMultiplicity,UnboundedHeightMultiplicity,and_comm (b:=_∈T W)] using many
  · rintro ⟨_,many⟩ W nw
    obtain ⟨U,nu,move⟩:=transfer W nw
    exact marked_normal_fiber_forces_marked_concentration s A.positive ⟨V,near,B,finer rb⟩ N nc unit orth n un angle
      (T U) (T W) rp move (many U nu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.angular_concentration_iff_normal_fiber
#print axioms TwoAxisHelicoid.Paper.marked_normal_multiplicity_sign
