import TwoAxisHelicoid.PaperSpinMarkedSurfacePatch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X → Z}

structure SpinPhysicalChartWindow (A : SpinMarkedSurfacePatch F) (p : ℝ) where
  data : SpinLocalBeltramiFamily (spinMarkedPathCoefficient A.read) p
  time : Set ℝ
  time_open : IsOpen time
  center_time : p∈time
  time_subset : time ⊆ data.time
  physical : Set X
  physical_open : IsOpen physical
  center_inside : A.center∈physical
  physical_source : physical ⊆ A.src.source
  radius : ℝ
  radius_pos : 0<radius
  read_core : ∀ (t : time) x, x∈physical →
    spinCenteredPlaneChart data.chart ⟨t.1,time_subset t.2⟩ (A.src x) ∈ ball 0 radius
  inverse_valid : ∀ (t : time) z, z∈closedBall 0 (2*radius) →
    (spinCenteredPlaneChart data.chart ⟨t.1,time_subset t.2⟩).symm z ∈ A.src.target ∩ data.disk

theorem spinPhysicalChartWindow_exists (A : SpinMarkedSurfacePatch F) {p : ℝ} (hp : p∈Icc 0 1) :
    Nonempty (SpinPhysicalChartWindow A p) := by
  obtain ⟨C⟩ := A.path hp
  let p0 : C.time := ⟨p,C.center⟩
  obtain ⟨T,V,r,hT,ht,hV,hv,hr,hin,hout⟩ := spinFamily_uniformCoordinateDisk C.chart p0
    (A.src.target ∩ C.disk) (A.src.open_target.inter C.disk_open) ⟨A.zero_inside,C.origin⟩ C.chart_joint C.inv_joint
  let U := Subtype.val '' T
  have hopen : IsOpen U := C.time_open.isOpenMap_subtype_val _ hT
  have hu : U⊆C.time := by rintro _ ⟨t,_,rfl⟩; exact t.2
  have getT (t : U) : (⟨t.1,hu t.2⟩ : C.time)∈T := by
    obtain ⟨q,hq,eq⟩ := t.2
    exact (show q=(⟨t.1,hu t.2⟩:C.time) from Subtype.ext eq) ▸ hq
  refine ⟨{
    data := C
    time := U
    time_open := hopen
    center_time := ⟨p0,ht,rfl⟩
    time_subset := hu
    physical := A.src.source ∩ A.src ⁻¹' V
    physical_open := A.src.isOpen_inter_preimage hV
    center_inside := ⟨A.inside,by change A.src A.center ∈ V; rwa [A.zero]⟩
    physical_source := fun _ h=>h.1
    radius := r
    radius_pos := hr
    read_core := fun t _ hx=>hin _ (getT t) _ hx.2
    inverse_valid := fun t z hz=>hout _ (getT t) z hz }⟩

variable {A : SpinMarkedSurfacePatch F} {p : ℝ} (W : SpinPhysicalChartWindow A p)

def SpinPhysicalChartWindow.plane (t : W.time) : ℂ ≃ₜ ℂ :=
  spinCenteredPlaneChart W.data.chart ⟨t.1,W.time_subset t.2⟩

def SpinPhysicalChartWindow.chart (t : W.time) : OpenPartialHomeomorph X ℂ where
  toFun x := W.plane t (A.src x)
  invFun z := A.src.symm ((W.plane t).symm z)
  source := A.src.source ∩ (fun x=> W.plane t (A.src x)) ⁻¹' ball 0 (2*W.radius)
  target := ball 0 (2*W.radius)
  map_source' := fun _ hx=>hx.2
  map_target' := by
    intro z hz
    have h := (W.inverse_valid t z (ball_subset_closedBall hz)).1
    change (W.plane t).symm z∈A.src.target at h
    refine ⟨A.src.map_target h,?_⟩
    change W.plane t (A.src (A.src.symm ((W.plane t).symm z))) ∈ ball 0 (2*W.radius)
    rwa [A.src.right_inv h,Homeomorph.apply_symm_apply]
  left_inv' := by
    intro x hx
    rw [Homeomorph.symm_apply_apply,A.src.left_inv hx.1]
  right_inv' := by
    intro z hz
    rw [A.src.right_inv (show (W.plane t).symm z∈A.src.target from (W.inverse_valid t z (ball_subset_closedBall hz)).1),Homeomorph.apply_symm_apply]
  open_source := A.src.isOpen_inter_preimage (isOpen_ball.preimage (W.plane t).continuous)
  open_target := isOpen_ball
  continuousOn_toFun := (W.plane t).continuous.comp_continuousOn (A.src.continuousOn.mono (fun _ h=>h.1))
  continuousOn_invFun := A.src.symm.continuousOn.comp (W.plane t).symm.continuous.continuousOn
    (fun z hz=>(W.inverse_valid t z (ball_subset_closedBall hz)).1)

theorem SpinPhysicalChartWindow.physical_in_source (t : W.time) : W.physical ⊆ (W.chart t).source := by
  intro x hx
  refine ⟨W.physical_source hx,?_⟩
  exact ball_subset_ball (by linarith [W.radius_pos]) (W.read_core t x hx)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPhysicalChartWindow_exists
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.chart
