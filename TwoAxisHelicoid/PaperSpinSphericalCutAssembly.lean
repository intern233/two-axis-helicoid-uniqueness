import TwoAxisHelicoid.PaperSpinCenteredSphereDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

structure SpinHoledSphere (J:Type) where
  disk : J→SpinParamDisk SpinRiemannSphere
  cut : J→ℝ
  positive : ∀j,0<cut j
  margin : ∀j,cut j<(disk j).radius
  apart : ∀i j,i≠j→Disjoint ((disk i).disk (disk i).radius) ((disk j).disk (disk j).radius)

namespace SpinHoledSphere
variable {J:Type} (B:SpinHoledSphere J)
def openHole (i:J):Set SpinRiemannSphere:=(B.disk i).chart.symm '' ball 0 (B.cut i)
def circle (i:J):Set SpinRiemannSphere:=(B.disk i).chart.symm '' sphere 0 (B.cut i)
def core:Set SpinRiemannSphere:=(⋃i,B.openHole i)ᶜ
def interiorCore:Set SpinRiemannSphere:=(⋃i,(B.disk i).disk (B.cut i))ᶜ

theorem openHole_open (i:J):IsOpen (B.openHole i):=by
  have dom:ball (0:ℂ) (B.cut i)⊆(B.disk i).chart.target:=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (B.margin i).le).trans (B.disk i).domain)
  exact (B.disk i).chart.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball dom

theorem core_closed:IsClosed B.core:=(isOpen_iUnion B.openHole_open).isClosed_compl

theorem circle_inside (j:J):B.circle j⊆B.core:=by
  rintro y ⟨z,hz,rfl⟩ h
  obtain ⟨i,u,hu,e⟩:=mem_iUnion.mp h
  have iz:u∈closedBall (0:ℂ) (B.disk i).radius:=closedBall_subset_closedBall (B.margin i).le (ball_subset_closedBall hu)
  have jz:z∈closedBall (0:ℂ) (B.disk j).radius:=closedBall_subset_closedBall (B.margin j).le (sphere_subset_closedBall hz)
  by_cases eq:i=j
  · subst i
    have uz:u=z:=(B.disk j).chart.symm.toOpenPartialHomeomorph.injOn ((B.disk j).domain iz) ((B.disk j).domain jz) e
    subst u
    have a:‖z‖<B.cut j:=by simpa only [mem_ball,dist_zero_right] using hu
    have b:‖z‖=B.cut j:=by simpa only [mem_sphere,dist_zero_right] using hz
    exact a.ne b
  · exact disjoint_left.mp (B.apart i j eq) ⟨u,iz,e⟩ ⟨z,jz,rfl⟩

theorem interiorCore_open [Finite J]:IsOpen B.interiorCore:=
  (isClosed_iUnion_of_finite (fun i=>((B.disk i).disk_compact (B.margin i).le).isClosed)).isOpen_compl

end SpinHoledSphere

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
def spinSphericalPiece {J:Type} (B:SpinHoledSphere J) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞):Set Y := c.symm '' B.core
def spinSphericalPort {J:Type} (B:SpinHoledSphere J) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (j:J):Set Y := c.symm '' B.circle j

structure SpinSphericalCutAssembly (Y:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] (V:Type) (J:V→Type) where
  block : ∀v,SpinHoledSphere (J v)
  chart : V→PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  target : ∀v,(block v).core⊆(chart v).target
  cover : ∀y:Y,∃v,y∈spinSphericalPiece (block v) (chart v)
  pairing : (Σv:V,J v) ≃ (Σv:V,J v)
  twice : ∀p,pairing (pairing p)=p
  distinct : ∀p,(pairing p).1≠p.1
  circles : ∀p:Σv:V,J v,spinSphericalPort (block p.1) (chart p.1) p.2=
    spinSphericalPort (block (pairing p).1) (chart (pairing p).1) (pairing p).2
  overlap : ∀v w:V,v≠w→∀y:Y,y∈spinSphericalPiece (block v) (chart v)→y∈spinSphericalPiece (block w) (chart w)→
    ∃i:J v,(pairing ⟨v,i⟩).1=w ∧ y∈spinSphericalPort (block v) (chart v) i

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.circle_inside
