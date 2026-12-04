import TwoAxisHelicoid.PaperSpinReferenceMarkJacobian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology
open scoped Manifold ContDiff SmoothPlanarSpin ComplexConjugate
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold Cp ω Z] {F : X→Z}

theorem spinOrientedMarkPatch {x : X} {U : Set X} (hU : IsOpen U) (hx : x∈U)
    (hf : ContMDiff Rp Rp ∞ F) (orient : 0 < LinearMap.det (mfderiv Rp Rp F x).toLinearMap) :
    ∃ A : SpinMarkedSurfacePatch F, A.center=x ∧ A.src.source⊆U ∧ SpinReferenceAnalytic A.src ∧ SpinReferenceAnalytic A.tgt := by
  let e := spinCenteredReference x
  let f := spinCenteredReference (F x)
  let V := U ∩ (F ⁻¹' f.source)
  have hV : IsOpen V := hU.inter (f.open_source.preimage hf.continuous)
  let a := e.restrOpen V hV
  have ha : x∈a.source := ⟨spinCenteredReference_contains x,hx,spinCenteredReference_contains (F x)⟩
  have dx : a x=0 := spinCenteredReference_zero x
  have z0 : (0:ℂ)∈a.target := dx ▸ a.map_source ha
  have maps : MapsTo F a.source f.source := fun _ h=>h.2.2
  let R := spinCenteredMarkRead F x
  have ds : ContDiffOn ℝ ∞ R a.target := by
    intro z hz
    exact (spinCenteredMarkRead_smooth hf hz.1 (maps (a.map_target hz))).contDiffWithinAt
  have jac : 0 < (conj (fderiv ℝ R 0 1)*fderiv ℝ R 0 I).im := by
    rw [←spin_plane_jacobian,spinCenteredMarkRead_fderiv ((hf x).mdifferentiableAt (by simp))]
    exact orient
  have cont := ((contDiffOn_infty_iff_fderiv_of_isOpen a.open_target).mp ds).2.continuousOn.continuousAt (a.open_target.mem_nhds z0)
  have cv (w : ℂ) : ContinuousAt (fun z=>fderiv ℝ R z w) 0 :=
    (ContinuousLinearMap.apply ℝ ℂ w).continuous.continuousAt.comp cont
  have area : ContinuousAt (fun z=> (conj (fderiv ℝ R z 1) * fderiv ℝ R z I).im) 0 :=
    Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp (cv 1)).mul (cv I))
  obtain ⟨T,hT,op,h0⟩ := mem_nhds_iff.mp (area (Ioi_mem_nhds jac))
  let W := a.source ∩ a ⁻¹' T
  have opW : IsOpen W := a.isOpen_inter_preimage op
  let b := a.restrOpen W opW
  have hb : x∈b.source := ⟨ha,ha,by change a x ∈ T; rwa [dx]⟩
  have hread (z : ℂ) (hz : z∈b.target) : z∈T := by
    have hz' := (b.map_target hz).2.2
    change a (a.symm z)∈T at hz'
    rwa [a.right_inv hz.1] at hz'
  let A : SpinMarkedSurfacePatch F := {
    src := b, tgt:=f, maps:=fun _ h=>maps h.1, center:=x, inside:=hb, zero:=dx
    smooth := ds.mono (fun _ h=>h.1)
    positive := fun z hz=>hT (hread z hz) }
  exact ⟨A,rfl,fun _ h=>h.1.2.1,((spinCenteredReference_analytic x).restrict V hV).restrict W opW,spinCenteredReference_analytic (F x)⟩

theorem spinOrientedMarkCover [T1Space X] (mark : X) (U : X→Set X) (op : ∀ x,IsOpen (U x)) (inside : ∀ x,x∈U x)
    (hf : ContMDiff Rp Rp ∞ F) (orient : ∀ x,0 < LinearMap.det (mfderiv Rp Rp F x).toLinearMap) :
    ∃ S : SpinMarkedHolomorphicCover F, (∀ x,(S.patch x).src.source ⊆ U x) ∧
      (∀ x, x≠mark → mark∉(S.patch x).src.source) ∧
      (∀ x, SpinReferenceAnalytic (S.patch x).src ∧ SpinReferenceAnalytic (S.patch x).tgt) := by
  classical
  let V (x : X) := if x=mark then U x else U x ∩ {mark}ᶜ
  have ov (x : X) : IsOpen (V x) := by
    by_cases h:x=mark
    · simpa only [V,h,ite_true] using op mark
    · simpa only [V,h,ite_false] using (op x).inter (isClosed_singleton (x:=mark)).isOpen_compl
  have iv (x : X) : x∈V x := by by_cases h:x=mark <;> simp [V,h,inside]
  choose A middle sub analytic target using fun x=>spinOrientedMarkPatch (ov x) (iv x) hf (orient x)
  refine ⟨{ patch:=A, center:=middle, source_transition:=fun x y _ hz=>spinReferenceTransition (analytic x) (analytic y) hz,
            target_transition:=fun x y _ hz=>spinReferenceTransition_nonzero (target x) (target y) hz },?_,?_,fun x=>⟨analytic x,target x⟩⟩
  · intro x y hy
    have hh := sub x hy
    by_cases h : x=mark
    · simpa only [V,h,ite_true] using hh
    · exact (show y∈U x ∩ {mark}ᶜ from by simpa only [V,h,ite_false] using hh).1
  · intro x h hx
    have hh := sub x hx
    simp [V,h] at hh

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinOrientedMarkCover
